// A 4-bit mod-10 counter with an embedded assertion. Its Tier-2 specification
// (spec/CounterSpec.lean) is a hand-written reference machine that the
// generated Lean model refines, checked by the Lean kernel alone.
module counter (
    input  wire       clk,
    input  wire       rst_n,
    input  wire       en,
    output reg  [3:0] q
);
    always @(posedge clk or negedge rst_n) begin
        if (!rst_n)
            q <= 4'd0;
        else if (en)
            q <= (q == 4'd9) ? 4'd0 : (q + 4'd1);
    end

    always @* assert (q <= 4'd9);
endmodule
