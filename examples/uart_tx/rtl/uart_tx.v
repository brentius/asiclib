// A minimal 8N1 UART transmitter: the first design ASIClib generates a Lean
// model for (M1) and proves a theorem about over every byte (no spec needed).
module uart_tx #(
    parameter integer CLKS_PER_BIT = 4
) (
    input  wire       clk,
    input  wire       rst_n,   // asynchronous, active low
    input  wire       start,   // sampled while idle
    input  wire [7:0] data,
    output reg        tx,      // registered line, idle high
    output wire       busy
);
    localparam integer TW = $clog2(CLKS_PER_BIT);

    reg [9:0]    frame;        // stop, data[7:0], start; shifted out LSB first
    reg [3:0]    left;         // bits still to send, 0 = idle
    reg [TW-1:0] tick;         // cycles left in the current bit

    assign busy = left != 4'd0;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            frame <= 10'd0;
            left  <= 4'd0;
            tick  <= {TW{1'b0}};
            tx    <= 1'b1;
        end else if (left == 4'd0) begin
            if (start) begin
                frame <= {1'b1, data, 1'b0};
                left  <= 4'd10;
                tick  <= CLKS_PER_BIT - 1;
                tx    <= 1'b0;
            end
        end else if (tick == 0) begin
            frame <= frame >> 1;
            left  <= left - 4'd1;
            tick  <= CLKS_PER_BIT - 1;
            tx    <= (left == 4'd1) ? 1'b1 : frame[1];
        end else begin
            tick <= tick - 1'b1;
        end
    end
endmodule
