// Contracts between cuts (M4 example). The cut `sat_acc` assumes its input
// stays below 8 and asserts that its saturating sum never passes 207. Its
// certificate is proved once, for the module; the parent `guarded_acc` meets
// the assumption by construction (it zero-extends a 3-bit input).
module sat_acc (input wire clk, input wire [3:0] d, output reg [7:0] acc);
    initial acc = 8'd0;
    always @(posedge clk) acc <= (acc > 8'd200) ? acc : acc + {4'd0, d};
    always @* begin
        assume (d < 4'd8);
        assert (acc <= 8'd207);
    end
endmodule

module guarded_acc (input wire clk, input wire [2:0] x, input wire [2:0] z,
                    output wire [7:0] y0, output wire [7:0] y1);
    sat_acc u0 (.clk(clk), .d({1'b0, x}), .acc(y0));
    sat_acc u1 (.clk(clk), .d({1'b0, x & z}), .acc(y1));
endmodule
