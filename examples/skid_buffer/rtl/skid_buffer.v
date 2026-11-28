// A two-entry skid buffer between two valid/ready interfaces (interface
// protocol example). Upstream (s_*) the design is the sink; downstream (m_*)
// it is the source, so it must hold m_valid and m_data while m_ready is low.
// No assertions are written: the obligations come from `[interfaces]`.
module skid_buffer #(parameter W = 8) (
    input  wire         clk,
    input  wire         rst_n,
    input  wire         s_valid,
    output wire         s_ready,
    input  wire [W-1:0] s_data,
    output wire         m_valid,
    input  wire         m_ready,
    output wire [W-1:0] m_data
);
    reg         full0, full1;      // full0: the output register; full1: the skid register
    reg [W-1:0] d0, d1;

    assign m_valid = full0;
    assign m_data  = d0;
    assign s_ready = !full1;

    wire pop  = full0 && m_ready;
    wire push = s_valid && s_ready;

    always @(posedge clk or negedge rst_n)
        if (!rst_n) begin
            full0 <= 1'b0; full1 <= 1'b0;
        end else begin
            case ({push, pop})
                2'b10: if (full0) full1 <= 1'b1; else full0 <= 1'b1;
                2'b01: if (full1) full1 <= 1'b0; else full0 <= 1'b0;
                default: ;  // push and pop together: occupancy unchanged
            endcase
        end

    always @(posedge clk) begin
        if (pop || !full0) begin
            // the output register takes the skid entry, else the input
            d0 <= full1 ? d1 : s_data;
        end
        if (push && full0 && !pop) d1 <= s_data;
    end
endmodule
