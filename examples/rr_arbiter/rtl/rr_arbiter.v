// A 4-way round-robin arbiter with embedded assertions (M4 example).
// The assertions are not inductive on their own: the one-hot grant relies on
// the rotating pointer staying one-hot, and the starvation bound on the
// pointer's position relative to each waiting requester. IC3 finds the
// strengthening; Lean re-proves it.
module rr_arbiter (
    input  wire       clk,
    input  wire       rst_n,
    input  wire [3:0] req,
    output wire [3:0] gnt
);
    reg [3:0] ptr;                 // one-hot: the requester with priority
    reg [2:0] wait0, wait1, wait2, wait3;

    wire [3:0] masked = req & ~(ptr - 4'd1);          // requesters at or after ptr
    wire [3:0] pick   = (masked != 0) ? masked : req;
    assign gnt = pick & (~pick + 4'd1);               // lowest set bit

    always @(posedge clk or negedge rst_n)
        if (!rst_n) ptr <= 4'b0001;
        else if (gnt != 0) ptr <= {gnt[2:0], gnt[3]};  // next after the granted one

    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin wait0 <= 0; wait1 <= 0; wait2 <= 0; wait3 <= 0; end
        else begin
            wait0 <= (req[0] && !gnt[0]) ? wait0 + 3'd1 : 3'd0;
            wait1 <= (req[1] && !gnt[1]) ? wait1 + 3'd1 : 3'd0;
            wait2 <= (req[2] && !gnt[2]) ? wait2 + 3'd1 : 3'd0;
            wait3 <= (req[3] && !gnt[3]) ? wait3 + 3'd1 : 3'd0;
        end

    always @* begin
        assert ((gnt & (gnt - 4'd1)) == 4'd0);        // at most one grant
        assert ((gnt & ~req) == 4'd0);                // only to requesters
        assert ((req == 4'd0) || (gnt != 4'd0));      // work-conserving
        assert (wait0 <= 3'd3 && wait1 <= 3'd3 && wait2 <= 3'd3 && wait3 <= 3'd3);  // no starvation
    end
endmodule
