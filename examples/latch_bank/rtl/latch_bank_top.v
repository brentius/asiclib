// A 4-byte instance of Metronome's latch configuration bank (cfg_latch_bank.v, cells_behav.v: copied from the
// Metronome repository, sizing/latch-bank-20261112). Every latch bit is an output.
module latch_bank_top (
    input        clk,
    input        rst_n,
    input        we,
    input  [1:0] waddr,
    input  [7:0] wdata,
    output [31:0] q
);
    cfg_latch_bank #(.BYTES(4)) u_bank (.clk(clk), .rst_n(rst_n), .we(we), .waddr(waddr), .wdata(wdata), .q(q));
endmodule
