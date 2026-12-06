package Emac;

import Vector::*;
import GetPut::*;
import ConfigReg::*;
import RegIf::*;
import RmiiTx::*;
import RmiiRx::*;
import EmacRegs::*;

// 本包不认识任何总线：对外只给中立的 RegIf，接哪种总线由 wrap 或装配决定。
//
// 本版是**缓冲区式** MAC：一帧一个缓冲区，软件填好写长度即发，收到一帧置位状态
// 让软件来取。不做描述符环——那要发起口能仲裁，与 dma 的散列聚集是同一件待办。
typedef struct {
  Bool promisc;
  Bool ptp;
} EmacCfg;

interface EmacPins;
  interface RmiiTxPins tx;
  interface RmiiRxPins rx;
endinterface

interface EmacIfc#(numeric type aw, numeric type dw, numeric type bufWords);
  interface RegIf#(aw, dw) regs;
  interface EmacPins       pins;
  (* always_ready *) method Bool irq;
endinterface

// 缓冲区里的字节地址：字索引宽度再加两位字内偏移。写死成 11 位的话
// bufWords 一过 512，接收半区的起点 half*4 就是 2048，装不进去（T0051）
// ——而清单里写的上界是 1024。宽度必须由参数推出来。
//
// 再取一个 11 位的下界：帧长寄存器就是 11 位，缓冲区小到 64 字时字节地址
// 只要 9 位，往帧长里放就成了扩位而不是截位，两个方向都要成立。
typedef TMax#(TAdd#(TLog#(TAdd#(n, 1)), 2), 11) BytePos#(numeric type n);

module mkEmac#(EmacCfg cfg)(EmacIfc#(aw, dw, bufWords))
    provisos (Mul#(TDiv#(dw, 8), 8, dw), Add#(_a, 13, aw), Add#(_b, 1, dw),
              Add#(_c, 32, dw), Add#(_d, 16, dw), Add#(_e, 11, dw),
              Add#(_f, 2, dw), Log#(TAdd#(bufWords, 1), _g),
              Add#(_h, TLog#(TAdd#(bufWords, 1)), 12),
              Add#(_i, TLog#(TAdd#(bufWords, 1)), 11),
              Add#(_j, 11, BytePos#(bufWords)),
              Add#(_k, TLog#(TAdd#(bufWords, 1)), BytePos#(bufWords)));

  EmacRegsIfc#(aw, dw, bufWords) r <- mkEmacRegs(EmacRegsCfg { ptp: cfg.ptp });
  RmiiTxIfc tx <- mkRmiiTx;
  RmiiRxIfc rx <- mkRmiiRx;

  Reg#(Bool)      txRun  <- mkConfigReg(False);
  Reg#(Bit#(11))  txLeft <- mkReg(0);
  Reg#(Bit#(11))  txHave <- mkReg(0);   // 软件真正给了多少字节，超出的补零
  Reg#(Bit#(BytePos#(bufWords))) txPos  <- mkReg(0);
  Reg#(Bool)      txPend <- mkReg(False);
  Reg#(Bool)      txErr  <- mkConfigReg(False);

  Reg#(Bit#(BytePos#(bufWords))) rxPos  <- mkConfigReg(0);
  Reg#(Bit#(48))  rxDst  <- mkConfigReg(0);
  Reg#(Bool)      rxDrop <- mkConfigReg(False);
  Reg#(Bit#(11))  rxLen  <- mkConfigReg(0);
  Reg#(Bool)      rxFull <- mkConfigReg(False);
  Reg#(Bool)      fcsBad <- mkConfigReg(False);
  Reg#(Bool)      rxOver <- mkConfigReg(False);
  Reg#(Bit#(32))  rxWord <- mkReg(0);
  Reg#(Bit#(64))  ptpCnt <- mkReg(0);
  Reg#(Bit#(32))  ptpTxR <- mkReg(0);
  Reg#(Bit#(32))  ptpRxR <- mkReg(0);
  Reg#(Bit#(2))   injPend[2] <- mkCReg(2, 0);

  // 接收落在缓冲区上半，发送在下半。半分点是编译期常数，不占逻辑。
  Integer half = valueOf(bufWords) / 2;
  // 802.3 的最大帧 1518 字节含 FCS；发送长度不含 FCS。两边都不许越过各自的半区
  Integer txMax = min(half * 4, 1514);
  Integer rxMax = min(half * 4, 1518);

  rule ptpTick (cfg.ptp);
    ptpCnt <= ptpCnt + 1;
  endrule

  // swmod 的脉冲与寄存器的新值差一拍，先记脉冲、下一拍再取长度
  rule mark;
    txPend <= r.txlen_wr;
    if (r.irq_set_wr && r.irq_set_wr_val != 0) injPend[1] <= r.irq_set_wr_val;
  endrule

  rule injIrq (injPend[0] != 0);
    r.ista_set(injPend[0]);
    injPend[0] <= 0;
  endrule

  rule startTx (txPend && !txRun && r.ctrl_en == 1);
    if (r.txlen > fromInteger(txMax)) begin
      // 不发。sendByte 按字节地址往下读，越过半分点读到的是接收半区：
      // 上一帧收到的数据会被原样发到线上。报 txerr，照常叫醒软件
      txErr <= True;
      r.ista_set(2'b01);
    end else begin
      txErr  <= False;
      txRun  <= True;
      // 802.3 的最小帧是 64 字节（含四字节 FCS），净荷不足 60 的由 MAC 补齐——
      // 不补就是个 runt，线上任何交换机都会丢掉，而软件这一侧什么也看不出来。
      txLeft <= (r.txlen < 60) ? 60 : r.txlen;
      txHave <= r.txlen;
      txPos  <= 0;
      if (cfg.ptp) ptpTxR <= ptpCnt[31:0];
    end
  endrule

  rule sendByte (txRun && txLeft != 0);
    Bit#(32) w = r.frame[txPos >> 2];
    Bit#(8)  raw = case (txPos[1:0])
                     0: w[7:0];
                     1: w[15:8];
                     2: w[23:16];
                     default: w[31:24];
                   endcase;
    // 补的是零，不是缓冲区里的旧内容——拿旧内容去补会把上一帧的残留发到线上，
    // 那正是 Etherleak（CVE-2003-0001）那一类的泄漏。
    Bit#(8)  b = (txPos >= zeroExtend(txHave)) ? 0 : raw;
    tx.tx.put(tuple2(b, txLeft == 1));
    txPos  <= txPos + 1;
    txLeft <= txLeft - 1;
  endrule

  rule endTx (txRun && txLeft == 0);
    txRun <= False;
    r.ista_set(2'b01);
  endrule

  rule recvByte (!rxFull);
    let x <- rx.rx.get;
    if (x.last) begin
      // 末尾那一拍只带校验结果，不带数据。过滤掉的、runt、超长的都不叫醒软件，
      // 缓冲区留给下一帧：runt 是冲突碎片（最小帧 64 字节含 FCS）；超长帧已经截断，
      // 截断之后 FCS 照样是对的，交出去软件看不出少了一截
      Bool keep = !rxDrop && !rxOver && rxPos >= 64;
      rxFull <= keep;
      rxLen  <= keep ? truncate(rxPos) : 0;
      fcsBad <= !x.fcsOk;
      rxPos  <= 0;
      rxDrop <= False;
      rxOver <= False;
      if (keep) begin
        r.ista_set(2'b10);
        if (cfg.ptp) ptpRxR <= ptpCnt[31:0];
      end
    end else if (rxPos < 6) begin
      // 前六个字节是目的地址。不开混杂模式就只收自己的与广播的，
      // 收完第六个字节当场决定这一帧还要不要往下写。
      Bit#(48) nd = {rxDst[39:0], x.dat};
      rxDst <= nd;
      // 特性决定这套过滤存不存在，寄存器位决定此刻开不开。
      // 原来直接看 cfg.promisc，特性一开过滤就永远关着，
      // 而软件那一位写得进去却什么也不改变。
      Bool loose = cfg.promisc && r.ctrl_promisc == 1;
      if (rxPos == 5 && !loose) begin
        Bit#(48) me = {r.machi, r.maclo};
        rxDrop <= (nd != me) && (nd != 48'hFFFF_FFFF_FFFF);
      end
      Bit#(BytePos#(bufWords)) p = rxPos + fromInteger(half * 4);
      Bit#(32) w = r.frame[p >> 2];
      Bit#(32) nw = case (p[1:0])
                      0: {w[31:8],  x.dat};
                      1: {w[31:16], x.dat, w[7:0]};
                      2: {w[31:24], x.dat, w[15:0]};
                      default: {x.dat, w[23:0]};
                    endcase;
      r.frame_in(truncate(p >> 2), nw);
      rxPos <= rxPos + 1;
    end else if (!rxDrop && rxPos < fromInteger(rxMax)) begin
      Bit#(BytePos#(bufWords)) p = rxPos + fromInteger(half * 4);
      Bit#(32) w = r.frame[p >> 2];
      Bit#(32) nw = case (p[1:0])
                      0: {w[31:8],  x.dat};
                      1: {w[31:16], x.dat, w[7:0]};
                      2: {w[31:24], x.dat, w[15:0]};
                      default: {x.dat, w[23:0]};
                    endcase;
      r.frame_in(truncate(p >> 2), nw);
      rxPos <= rxPos + 1;
    end else if (!rxDrop) begin
      rxOver <= True;
    end
  endrule

  // 软件读过 rxlen 就把缓冲区放回去，等下一帧
  rule rearm (r.rxlen_rd && rxFull);
    rxFull <= False;
    fcsBad <= False;
  endrule

  // volatile 字段：没有存储，硬件每拍驱动
  rule status;
    r.rxlen_in(rxLen);
    r.status_txbusy_in(txRun ? 1 : 0);
    r.status_rxfull_in(rxFull ? 1 : 0);
    r.status_fcserr_in(fcsBad ? 1 : 0);
    r.status_txerr_in(txErr ? 1 : 0);
    r.ptp_lo_in(cfg.ptp ? ptpCnt[31:0] : 0);
    r.ptp_hi_in(cfg.ptp ? ptpCnt[63:32] : 0);
    r.ptp_tx_ts_in(ptpTxR);
    r.ptp_rx_ts_in(ptpRxR);
    r.arch_id_in(32'h0700_0001);
    r.cap_in({30'b0, pack(cfg.ptp), pack(cfg.promisc)});
    r.version_in(32'h0001_0000);
  endrule

  // 环回：把发送侧的两根线喂回接收侧，外面那一路照旧存在、只是被忽略。
  // 没有 PHY 也能自检一整帧，这正是 ctrl.loop 该有的样子。
  function Action feedRx(Bit#(2) d, Bool dv, Bool er) =
    (r.ctrl_loop == 1)
      ? rx.pins.wire_in(tx.pins.txd, tx.pins.tx_en, False)
      : rx.pins.wire_in(d, dv, er);

  // 接口先做成一个值再挂上去：直接内嵌 interface rx 的话，
  // 那个名字会盖住模块里的 rx 子模块
  RmiiRxPins rxLoop = interface RmiiRxPins;
                        method wire_in = feedRx;
                      endinterface;
  interface regs = r.regs;

  interface EmacPins pins;
    interface tx = tx.pins;
    interface rx = rxLoop;
  endinterface
  method Bool irq = ((r.ie_txdone == 1) && r.ista[0] == 1)
                 || ((r.ie_rxdone == 1) && r.ista[1] == 1);
endmodule

endpackage
