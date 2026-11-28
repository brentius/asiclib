// Gate-level netlist of rtl/uart_tx.v on examples/lib/demo.lib (Yosys synth; dfflibmap; abc -liberty).

module uart_tx(clk, rst_n, start, data, tx, busy);
  input clk;
  wire clk;
  input rst_n;
  wire rst_n;
  input start;
  wire start;
  input [7:0] data;
  wire [7:0] data;
  output tx;
  wire tx;
  output busy;
  wire busy;
  wire _000_;
  wire _001_;
  wire _002_;
  wire _003_;
  wire _004_;
  wire _005_;
  wire _006_;
  wire _007_;
  wire _008_;
  wire _009_;
  wire _010_;
  wire _011_;
  wire _012_;
  wire _013_;
  wire _014_;
  wire _015_;
  wire _016_;
  wire _017_;
  wire _018_;
  wire _019_;
  wire _020_;
  wire _021_;
  wire _022_;
  wire _023_;
  wire _024_;
  wire _025_;
  wire _026_;
  wire _027_;
  wire _028_;
  wire _029_;
  wire _030_;
  wire _031_;
  wire _032_;
  wire _033_;
  wire _034_;
  wire _035_;
  wire _036_;
  wire _037_;
  wire _038_;
  wire _039_;
  wire _040_;
  wire _041_;
  wire _042_;
  wire _043_;
  wire _044_;
  wire _045_;
  wire _046_;
  wire _047_;
  wire _048_;
  wire _049_;
  wire [9:0] frame;
  wire [3:0] left;
  wire [1:0] tick;
  INVx1 _050_ (
    .A(tick[0]),
    .Y(_017_)
  );
  INVx1 _051_ (
    .A(_000_),
    .Y(tx)
  );
  NAND2x1 _052_ (
    .A(tick[0]),
    .B(_023_),
    .Y(_025_)
  );
  NAND2x1 _053_ (
    .A(_024_),
    .B(_025_),
    .Y(_016_)
  );
  NOR2x1 _054_ (
    .A(tick[0]),
    .B(tick[1]),
    .Y(_026_)
  );
  INVx1 _055_ (
    .A(_026_),
    .Y(_027_)
  );
  AOI21x1 _056_ (
    .A1(_018_),
    .A2(_022_),
    .B(_027_),
    .Y(_028_)
  );
  NAND2x1 _057_ (
    .A(busy),
    .B(_026_),
    .Y(_029_)
  );
  NAND2x1 _058_ (
    .A(start),
    .B(_023_),
    .Y(_030_)
  );
  AOI21x1 _059_ (
    .A1(start),
    .A2(_023_),
    .B(_028_),
    .Y(_031_)
  );
  NOR2x1 _060_ (
    .A(frame[1]),
    .B(_022_),
    .Y(_032_)
  );
  NOR2x1 _061_ (
    .A(_029_),
    .B(_032_),
    .Y(_033_)
  );
  INVx1 _062_ (
    .A(left[0]),
    .Y(_018_)
  );
  AOI21x1 _063_ (
    .A1(tx),
    .A2(_031_),
    .B(_033_),
    .Y(_015_)
  );
  MUX2x1 _064_ (
    .A(frame[7]),
    .B(data[5]),
    .S(_023_),
    .Y(_034_)
  );
  MUX2x1 _065_ (
    .A(_034_),
    .B(frame[6]),
    .S(_031_),
    .Y(_014_)
  );
  MUX2x1 _066_ (
    .A(frame[8]),
    .B(data[6]),
    .S(_023_),
    .Y(_035_)
  );
  MUX2x1 _067_ (
    .A(_035_),
    .B(frame[7]),
    .S(_031_),
    .Y(_013_)
  );
  NAND2x1 _068_ (
    .A(tick[1]),
    .B(_024_),
    .Y(_036_)
  );
  AND2x1 _069_ (
    .A(_031_),
    .B(_036_),
    .Y(_037_)
  );
  INVx1 _070_ (
    .A(_037_),
    .Y(_012_)
  );
  MUX2x1 _071_ (
    .A(_027_),
    .B(_028_),
    .S(_018_),
    .Y(_011_)
  );
  NOR2x1 _072_ (
    .A(left[0]),
    .B(_031_),
    .Y(_038_)
  );
  INVx1 _073_ (
    .A(left[1]),
    .Y(_019_)
  );
  NAND2x1 _074_ (
    .A(_019_),
    .B(_038_),
    .Y(_039_)
  );
  OR2x1 _075_ (
    .A(left[2]),
    .B(_039_),
    .Y(_040_)
  );
  NAND2x1 _076_ (
    .A(left[2]),
    .B(_039_),
    .Y(_041_)
  );
  OAI21x1 _077_ (
    .A1(_020_),
    .A2(_040_),
    .B(_041_),
    .Y(_010_)
  );
  MUX2x1 _078_ (
    .A(frame[6]),
    .B(data[4]),
    .S(_023_),
    .Y(_042_)
  );
  MUX2x1 _079_ (
    .A(_042_),
    .B(frame[5]),
    .S(_031_),
    .Y(_009_)
  );
  XNOR2x1 _080_ (
    .A(_019_),
    .B(_038_),
    .Y(_008_)
  );
  MUX2x1 _081_ (
    .A(frame[2]),
    .B(data[0]),
    .S(_023_),
    .Y(_043_)
  );
  MUX2x1 _082_ (
    .A(_043_),
    .B(frame[1]),
    .S(_031_),
    .Y(_007_)
  );
  MUX2x1 _083_ (
    .A(frame[3]),
    .B(data[1]),
    .S(_023_),
    .Y(_044_)
  );
  INVx1 _084_ (
    .A(left[3]),
    .Y(_020_)
  );
  MUX2x1 _085_ (
    .A(_044_),
    .B(frame[2]),
    .S(_031_),
    .Y(_006_)
  );
  OAI21x1 _086_ (
    .A1(left[2]),
    .A2(_039_),
    .B(left[3]),
    .Y(_045_)
  );
  NAND2x1 _087_ (
    .A(_030_),
    .B(_045_),
    .Y(_005_)
  );
  NAND2x1 _088_ (
    .A(frame[9]),
    .B(_029_),
    .Y(_046_)
  );
  NAND2x1 _089_ (
    .A(_030_),
    .B(_046_),
    .Y(_004_)
  );
  MUX2x1 _090_ (
    .A(frame[5]),
    .B(data[3]),
    .S(_023_),
    .Y(_047_)
  );
  MUX2x1 _091_ (
    .A(_047_),
    .B(frame[4]),
    .S(_031_),
    .Y(_003_)
  );
  MUX2x1 _092_ (
    .A(frame[4]),
    .B(data[2]),
    .S(_023_),
    .Y(_048_)
  );
  MUX2x1 _093_ (
    .A(_048_),
    .B(frame[3]),
    .S(_031_),
    .Y(_002_)
  );
  MUX2x1 _094_ (
    .A(frame[9]),
    .B(data[7]),
    .S(_023_),
    .Y(_049_)
  );
  OR2x1 _095_ (
    .A(left[2]),
    .B(left[1]),
    .Y(_021_)
  );
  MUX2x1 _096_ (
    .A(_049_),
    .B(frame[8]),
    .S(_031_),
    .Y(_001_)
  );
  NOR2x1 _097_ (
    .A(left[3]),
    .B(_021_),
    .Y(_022_)
  );
  AND2x1 _098_ (
    .A(_018_),
    .B(_022_),
    .Y(_023_)
  );
  INVx1 _099_ (
    .A(_023_),
    .Y(busy)
  );
  OAI21x1 _100_ (
    .A1(start),
    .A2(busy),
    .B(_017_),
    .Y(_024_)
  );
  DFFRx1 _101_ (
    .CLK(clk),
    .D(_015_),
    .Q(_000_),
    .RN(rst_n)
  );
  DFFRx1 _102_ (
    .CLK(clk),
    .D(_016_),
    .Q(tick[0]),
    .RN(rst_n)
  );
  DFFRx1 _103_ (
    .CLK(clk),
    .D(_012_),
    .Q(tick[1]),
    .RN(rst_n)
  );
  DFFRx1 _104_ (
    .CLK(clk),
    .D(_007_),
    .Q(frame[1]),
    .RN(rst_n)
  );
  DFFRx1 _105_ (
    .CLK(clk),
    .D(_006_),
    .Q(frame[2]),
    .RN(rst_n)
  );
  DFFRx1 _106_ (
    .CLK(clk),
    .D(_002_),
    .Q(frame[3]),
    .RN(rst_n)
  );
  DFFRx1 _107_ (
    .CLK(clk),
    .D(_003_),
    .Q(frame[4]),
    .RN(rst_n)
  );
  DFFRx1 _108_ (
    .CLK(clk),
    .D(_009_),
    .Q(frame[5]),
    .RN(rst_n)
  );
  DFFRx1 _109_ (
    .CLK(clk),
    .D(_014_),
    .Q(frame[6]),
    .RN(rst_n)
  );
  DFFRx1 _110_ (
    .CLK(clk),
    .D(_013_),
    .Q(frame[7]),
    .RN(rst_n)
  );
  DFFRx1 _111_ (
    .CLK(clk),
    .D(_001_),
    .Q(frame[8]),
    .RN(rst_n)
  );
  DFFRx1 _112_ (
    .CLK(clk),
    .D(_004_),
    .Q(frame[9]),
    .RN(rst_n)
  );
  DFFRx1 _113_ (
    .CLK(clk),
    .D(_011_),
    .Q(left[0]),
    .RN(rst_n)
  );
  DFFRx1 _114_ (
    .CLK(clk),
    .D(_008_),
    .Q(left[1]),
    .RN(rst_n)
  );
  DFFRx1 _115_ (
    .CLK(clk),
    .D(_010_),
    .Q(left[2]),
    .RN(rst_n)
  );
  DFFRx1 _116_ (
    .CLK(clk),
    .D(_005_),
    .Q(left[3]),
    .RN(rst_n)
  );
endmodule
