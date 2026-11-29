// Two independent clock domains (M6 example): a counter on `clk_a` stops at 5
// and records that it did, while a counter on `clk_b` runs freely. An embedded
// assertion relates only the clk_a domain, so it holds under every interleaving
// of the two clocks. The clocks are unrelated: no ratio or phase is assumed.
module two_clocks (
    input  wire       clk_a,
    input  wire       clk_b,
    input  wire       en_b,
    output reg  [3:0] a_cnt,
    output reg  [3:0] b_cnt,
    output wire [3:0] mix
);
    reg a_stuck;

    initial begin
        a_cnt = 4'd0;
        b_cnt = 4'd0;
        a_stuck = 1'b0;
    end

    always @(posedge clk_a) begin
        if (a_cnt == 4'd5) a_stuck <= 1'b1;
        else               a_cnt <= a_cnt + 4'd1;
    end

    always @(posedge clk_b)
        if (en_b) b_cnt <= b_cnt + 4'd1;

    always @* if (a_stuck) assert (a_cnt == 4'd5);

    assign mix = a_cnt ^ b_cnt;
endmodule
