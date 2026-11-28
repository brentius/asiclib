// Two accumulators behind a shared front end: a small design with a
// hierarchy, used to test cuts (M3). `acc` is kept as a cut.
module acc #(parameter W = 8) (
    input  wire         clk,
    input  wire         rst_n,
    input  wire         en,
    input  wire         clr,
    input  wire [W-1:0] d,
    output wire [W-1:0] q,
    output wire         wrap
);
    reg [W-1:0] sum;
    reg         carry;
    wire [W:0]  nx = {1'b0, sum} + {1'b0, d};
    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin sum <= 0; carry <= 0; end
        else if (clr) begin sum <= 0; carry <= 0; end
        else if (en) begin sum <= nx[W-1:0]; carry <= nx[W]; end
    assign q = sum;
    assign wrap = carry;
endmodule

module acc_pair (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       sel,
    input  wire [7:0] d,
    output wire [7:0] q0,
    output wire [7:0] q1,
    output wire       any_wrap
);
    reg [1:0] phase;
    always @(posedge clk or negedge rst_n)
        if (!rst_n) phase <= 0; else phase <= phase + 1;
    wire [7:0] q0_i, q1_i;
    wire w0, w1;
    // u0 never clears (a constant input: flattening folds it away)
    acc #(.W(8)) u0 (.clk(clk), .rst_n(rst_n), .en(sel),  .clr(1'b0),        .d(d),           .q(q0_i), .wrap(w0));
    acc #(.W(8)) u1 (.clk(clk), .rst_n(rst_n), .en(!sel), .clr(phase == 3), .d(d ^ q0_i),    .q(q1_i), .wrap(w1));
    assign q0 = q0_i;
    assign q1 = q1_i;
    assign any_wrap = w0 | w1;
endmodule
