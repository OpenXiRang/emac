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
// 支持两种模式：
// 1. 缓冲区模式：一帧一个缓冲区，软件填好写长度即发，收到一帧置位状态让软件来取。
// 2. BD-DMA 模式（bdDma 特性）：8 字节描述符环驱动收发与回写 OWN/LEN。
typedef struct {
  Bool promisc;
  Bool ptp;
  Bool bdDma;
} EmacCfg;

interface EmacPins;
  interface RmiiTxPins tx;
  interface RmiiRxPins rx;
endinterface

interface EmacIfc#(numeric type aw, numeric type dw, numeric type bufWords);
  interface RegIf#(aw, dw)      regs;
  interface EmacPins            pins;
  interface RegManager#(32, 32) dma;
  (* always_ready *) method Bool irq;
endinterface

typedef enum { TdIdle, TdFetchPtr, TdFetchCtl, TdRdWord, TdWrFrameWait, TdStartMac, TdWaitMac, TdWrBack, TdWrErr } TxDmaSt deriving (Bits, Eq);
typedef enum { RdIdle, RdFetchPtr, RdFetchCtl, RdWrData, RdWrBack, RdWrErr } RxDmaSt deriving (Bits, Eq);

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
              Add#(_k, TLog#(TAdd#(bufWords, 1)), BytePos#(bufWords)),
              Add#(_l, 6, dw),
              Add#(_m, 8, dw),
              Add#(_n, 10, BytePos#(bufWords)));

  EmacRegsIfc#(aw, dw, bufWords) r <- mkEmacRegs(EmacRegsCfg { ptp: cfg.ptp, bdDma: cfg.bdDma });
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

  // BD-DMA registers and shared RegManager arbiter state
  Wire#(Bool)            dmaRdy  <- mkDWire(False);
  Wire#(Bool)            dmaRspV <- mkDWire(False);
  Wire#(RegRsp#(32))     dmaRspX <- mkDWire(unpack(0));

  Reg#(Bool)             dmaBusy   <- mkConfigReg(False);
  Reg#(Bool)             dmaSent   <- mkConfigReg(False);
  Reg#(Bit#(1))          dmaWho    <- mkReg(0);
  Reg#(Bit#(1))          dmaLast   <- mkReg(1);
  Reg#(RegReq#(32, 32))  dmaCurReq <- mkReg(unpack(0));
  Reg#(Bool)             dmaErr[2] <- mkCReg(2, False);

  Reg#(TxDmaSt)  tdSt        <- mkConfigReg(TdIdle);
  Reg#(Bit#(6))  txHead      <- mkConfigReg(0);
  Reg#(Bit#(6))  txMaskR     <- mkReg(3);
  Reg#(Bit#(32)) txBufAddr   <- mkReg(0);
  Reg#(Bit#(11)) txDmaLen    <- mkReg(0);
  Reg#(Bit#(10)) txDmaWords  <- mkReg(0);
  Reg#(Bit#(10)) txDmaIdx    <- mkReg(0);
  Reg#(Bit#(32)) txWordBuf   <- mkReg(0);
  Reg#(Bool)     txWordValid <- mkConfigReg(False);
  Reg#(Bit#(8))  txDoneCnt   <- mkConfigReg(0);
  Reg#(Bool)     txKickPend[2] <- mkCReg(2, False);
  Reg#(Bool)     txChainPend   <- mkReg(False);
  Reg#(Bool)     txDmaArm[2]   <- mkCReg(2, False);

  Reg#(RxDmaSt)  rdSt        <- mkConfigReg(RdIdle);
  Reg#(Bit#(6))  rxHead      <- mkConfigReg(0);
  Reg#(Bit#(6))  rxMaskR     <- mkReg(3);
  Reg#(Bit#(32)) rxBufAddr   <- mkReg(0);
  Reg#(Bit#(10)) rxDmaWords  <- mkReg(0);
  Reg#(Bit#(10)) rxDmaIdx    <- mkReg(0);
  Reg#(Bit#(8))  rxDoneCnt   <- mkConfigReg(0);
  Reg#(Bool)     rxArm[2]    <- mkCReg(2, False);
  Reg#(Bit#(1))  rxEnWas     <- mkReg(0);
  Reg#(Bool)     rxDmaRel[2] <- mkCReg(2, False);

  // 接收落在缓冲区上半，发送在下半。半分点是编译期常数，不占逻辑。
  Integer half = valueOf(bufWords) / 2;
  // 802.3 的最大帧 1518 字节含 FCS；发送长度不含 FCS。两边都不许越过各自的半区
  Integer txMax = min(half * 4, 1514);
  Integer rxMax = min(half * 4, 1518);

  rule ptpTick (cfg.ptp);
    ptpCnt <= ptpCnt + 1;
  endrule

  // swmod 的脉冲与寄存器的新值差一拍，先记脉冲、下一拍再取长度
  // 注意：mark 绝不能读同一拍写入的 rx_en 等寄存器，否则写 dma_ctrl 的规则会压掉 mark 导致丢 kick 脉冲。
  rule mark;
    txPend <= r.txlen_wr;
    if (r.irq_set_wr && r.irq_set_wr_val != 0) injPend[1] <= r.irq_set_wr_val;
    if (cfg.bdDma) begin
      Bool doTxKick = r.dma_ctrl_tx_kick_wr && r.dma_ctrl_tx_kick_wr_val == 1;
      Bool doRxKick = r.dma_ctrl_rx_kick_wr && r.dma_ctrl_rx_kick_wr_val == 1;
      if (doTxKick) txKickPend[1] <= True;
      if (doRxKick) rxArm[1]      <= True;
      if (doTxKick || doRxKick) dmaErr[1] <= False;
    end
  endrule

  rule track_rx_en (cfg.bdDma);
    rxEnWas <= r.dma_ctrl_rx_en;
    if (r.dma_ctrl_rx_en == 1 && rxEnWas == 0) rxArm[0] <= True;
  endrule

  rule injIrq (injPend[0] != 0);
    r.ista_set(injPend[0]);
    injPend[0] <= 0;
  endrule

  rule startTx ((txPend || txDmaArm[0]) && !txRun && r.ctrl_en == 1);
    Bit#(11) lenReq = txDmaArm[0] ? txDmaLen : r.txlen;
    if (txDmaArm[0]) txDmaArm[0] <= False;
    if (lenReq > fromInteger(txMax)) begin
      // 不发。sendByte 按字节地址往下读，越过半分点读到的是接收半区：
      // 上一帧收到的数据会被原样发到线上。报 txerr，照常叫醒软件
      txErr <= True;
      r.ista_set(2'b01);
    end else begin
      txErr  <= False;
      txRun  <= True;
      // 802.3 的最小帧是 64 字节（含四字节 FCS），净荷不足 60 的由 MAC 补齐——
      // 不补就是个 runt，线上任何交换机都会丢掉，而软件这一侧什么也看不出来。
      txLeft <= (lenReq < 60) ? 60 : lenReq;
      txHave <= lenReq;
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

  // 软件读过 rxlen 或 RX BD-DMA 完成写回后，把缓冲区放回去，等下一帧
  rule rearm (r.rxlen_rd && rxFull && !(cfg.bdDma && rxDmaRel[0]));
    rxFull <= False;
    fcsBad <= False;
  endrule

  rule rearm_dma (cfg.bdDma && rxDmaRel[0] && rxFull);
    rxFull      <= False;
    fcsBad      <= False;
    rxDmaRel[0] <= False;
  endrule

  rule rearm_dma_drop (cfg.bdDma && rxDmaRel[0] && !rxFull);
    rxDmaRel[0] <= False;
  endrule

  // BD-DMA TX/RX engines & arbiter
  Bool txDmaOwned = dmaBusy && (dmaWho == 0);
  Bool rxDmaOwned = dmaBusy && (dmaWho == 1);

  rule td_start (cfg.bdDma && !txDmaOwned && tdSt == TdIdle && r.dma_ctrl_tx_en == 1 && !txRun && (txKickPend[0] || txChainPend));
    txKickPend[0] <= False;
    txChainPend   <= False;
    txMaskR       <= r.tx_ring_mask;
    tdSt          <= TdFetchPtr;
  endrule

  rule rd_start (cfg.bdDma && !rxDmaOwned && rdSt == RdIdle && r.dma_ctrl_rx_en == 1 && rxFull && !rxDmaRel[0] && rxArm[0]);
    rxMaskR <= r.rx_ring_mask;
    rdSt    <= RdFetchPtr;
  endrule

  (* preempts = "recvByte, dma_store_frame" *)
  rule dma_store_frame (cfg.bdDma && !txDmaOwned && tdSt == TdWrFrameWait && txWordValid);
    Bit#(BytePos#(bufWords)) txFrameIdx = zeroExtend(txDmaIdx);
    r.frame_in(truncate(txFrameIdx), txWordBuf);
    txWordValid <= False;
    if (txDmaIdx + 1 >= txDmaWords) begin
      tdSt <= TdStartMac;
    end else begin
      txDmaIdx <= txDmaIdx + 1;
      tdSt     <= TdRdWord;
    end
  endrule

  rule td_kick_mac (cfg.bdDma && !txDmaOwned && tdSt == TdStartMac && !txRun && r.ctrl_en == 1);
    txDmaArm[1] <= True;
    tdSt        <= TdWaitMac;
  endrule

  rule td_wait_mac (cfg.bdDma && !txDmaOwned && tdSt == TdWaitMac && !txDmaArm[0] && !txRun);
    tdSt <= TdWrBack;
  endrule

  Bool txNeedBus = (tdSt == TdFetchPtr) || (tdSt == TdFetchCtl) || (tdSt == TdRdWord) || (tdSt == TdWrBack) || (tdSt == TdWrErr);
  Bool rxNeedBus = (rdSt == RdFetchPtr) || (rdSt == RdFetchCtl) || (rdSt == RdWrData) || (rdSt == RdWrBack) || (rdSt == RdWrErr);

  Bit#(32) txDescAddr = r.tx_ring_base + (zeroExtend(txHead) << 3);
  Bit#(32) rxDescAddr = r.rx_ring_base + (zeroExtend(rxHead) << 3);

  rule dma_issue (cfg.bdDma && !dmaBusy && (txNeedBus || rxNeedBus));
    Bool pickTx = txNeedBus && (!rxNeedBus || dmaLast == 1);
    RegReq#(32, 32) q = RegReq { addr: 0, write: False, wdata: 0, wstrb: 4'hF };
    if (pickTx) begin
      case (tdSt)
        TdFetchPtr: q = RegReq { addr: txDescAddr,     write: False, wdata: 0, wstrb: 4'hF };
        TdFetchCtl: q = RegReq { addr: txDescAddr + 4, write: False, wdata: 0, wstrb: 4'hF };
        TdRdWord:   q = RegReq { addr: txBufAddr + (zeroExtend(txDmaIdx) << 2), write: False, wdata: 0, wstrb: 4'hF };
        TdWrBack:   q = RegReq { addr: txDescAddr + 4, write: True,  wdata: {21'b0, txDmaLen}, wstrb: 4'hF };
        TdWrErr:    q = RegReq { addr: txDescAddr + 4, write: True,  wdata: {2'b01, 19'b0, txDmaLen}, wstrb: 4'hF };
      endcase
    end else begin
      Bit#(BytePos#(bufWords)) rxFrameIdx = fromInteger(half) + zeroExtend(rxDmaIdx);
      Bit#(32) rxWord = r.frame[rxFrameIdx];
      case (rdSt)
        RdFetchPtr: q = RegReq { addr: rxDescAddr,     write: False, wdata: 0, wstrb: 4'hF };
        RdFetchCtl: q = RegReq { addr: rxDescAddr + 4, write: False, wdata: 0, wstrb: 4'hF };
        RdWrData:   q = RegReq { addr: rxBufAddr + (zeroExtend(rxDmaIdx) << 2), write: True, wdata: rxWord, wstrb: 4'hF };
        RdWrBack:   q = RegReq { addr: rxDescAddr + 4, write: True,  wdata: {1'b0, pack(fcsBad), 19'b0, rxLen}, wstrb: 4'hF };
        RdWrErr:    q = RegReq { addr: rxDescAddr + 4, write: True,  wdata: {2'b01, 19'b0, rxLen}, wstrb: 4'hF };
      endcase
    end
    dmaCurReq <= q;
    dmaWho    <= pickTx ? 0 : 1;
    dmaLast   <= pickTx ? 0 : 1;
    dmaBusy   <= True;
    dmaSent   <= False;
  endrule

  rule dma_ack (cfg.bdDma && dmaBusy && !dmaSent && dmaRdy && !dmaRspV);
    dmaSent <= True;
  endrule

  rule dma_rsp (cfg.bdDma && dmaBusy && dmaRspV);
    dmaBusy <= False;
    dmaSent <= False;
    if (dmaRspX.err) begin
      dmaErr[0] <= True;
      if (dmaWho == 0) tdSt <= TdIdle;
      else begin rdSt <= RdIdle; rxArm[0] <= False; end
    end else if (dmaWho == 0) begin
      case (tdSt)
        TdFetchPtr: begin
          txBufAddr <= dmaRspX.rdata;
          tdSt      <= TdFetchCtl;
        end
        TdFetchCtl: begin
          Bit#(1)  own = dmaRspX.rdata[31];
          Bit#(11) ln  = dmaRspX.rdata[10:0];
          if (own == 0) begin
            tdSt <= TdIdle;
          end else if (ln == 0 || ln > fromInteger(txMax) || txBufAddr[1:0] != 0) begin
            txDmaLen  <= ln;
            dmaErr[0] <= True;
            tdSt      <= TdWrErr;
          end else begin
            txDmaLen   <= ln;
            txDmaWords <= truncate((zeroExtend(ln) + 12'd3) >> 2);
            txDmaIdx   <= 0;
            tdSt       <= TdRdWord;
          end
        end
        TdRdWord: begin
          txWordBuf   <= dmaRspX.rdata;
          txWordValid <= True;
          tdSt        <= TdWrFrameWait;
        end
        TdWrBack: begin
          txHead      <= (txHead + 1) & txMaskR;
          txDoneCnt   <= txDoneCnt + 1;
          txChainPend <= True;
          tdSt        <= TdIdle;
        end
        TdWrErr: begin
          txHead <= (txHead + 1) & txMaskR;
          tdSt   <= TdIdle;
        end
      endcase
    end else begin
      case (rdSt)
        RdFetchPtr: begin
          rxBufAddr <= dmaRspX.rdata;
          rdSt      <= RdFetchCtl;
        end
        RdFetchCtl: begin
          if (dmaRspX.rdata[31] == 0) begin
            rxArm[0] <= False;
            rdSt     <= RdIdle;
          end else if (rxBufAddr[1:0] != 0) begin
            dmaErr[0] <= True;
            rdSt      <= RdWrErr;
          end else begin
            rxDmaWords <= truncate((zeroExtend(rxLen) + 12'd3) >> 2);
            rxDmaIdx   <= 0;
            rdSt       <= RdWrData;
          end
        end
        RdWrData: begin
          if (rxDmaIdx + 1 >= rxDmaWords) rdSt <= RdWrBack;
          else rxDmaIdx <= rxDmaIdx + 1;
        end
        RdWrBack: begin
          rxHead      <= (rxHead + 1) & rxMaskR;
          rxDoneCnt   <= rxDoneCnt + 1;
          rxDmaRel[1] <= True;
          rdSt        <= RdIdle;
        end
        RdWrErr: begin
          rxHead   <= (rxHead + 1) & rxMaskR;
          rxArm[0] <= False;
          rdSt     <= RdIdle;
        end
      endcase
    end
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
    r.tx_ring_head_in(cfg.bdDma ? txHead : 0);
    r.rx_ring_head_in(cfg.bdDma ? rxHead : 0);
    r.dma_stat_tx_busy_in(pack(cfg.bdDma && tdSt != TdIdle));
    r.dma_stat_rx_busy_in(pack(cfg.bdDma && rdSt != RdIdle));
    r.dma_stat_err_in(pack(cfg.bdDma && dmaErr[0]));
    r.dma_stat_tx_done_cnt_in(cfg.bdDma ? txDoneCnt : 0);
    r.dma_stat_rx_done_cnt_in(cfg.bdDma ? rxDoneCnt : 0);
    r.arch_id_in(32'h0700_0001);
    r.cap_in({29'b0, pack(cfg.bdDma), pack(cfg.ptp), pack(cfg.promisc)});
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
  interface RegManager dma;
    method Bool valid = cfg.bdDma && dmaBusy && !dmaSent;
    method RegReq#(32, 32) req = dmaCurReq;
    method Action ready(Bool v);
      dmaRdy._write(v);
    endmethod
    method Action resp(Bool v, RegRsp#(32) x);
      dmaRspV._write(v);
      dmaRspX._write(x);
    endmethod
  endinterface
  method Bool irq = ((r.ie_txdone == 1) && r.ista[0] == 1)
                 || ((r.ie_rxdone == 1) && r.ista[1] == 1);
endmodule

endpackage
