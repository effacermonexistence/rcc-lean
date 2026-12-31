// Additional contact in series with the original actuator, NOT an ACK source.
// One positive master edge = one discretized physical observation. The
// independent guard strobe can be missing. Cold start takes precedence.
// i[0] pre-final request (untrusted), i[1] maintained loop intact,
// i[2] independent health input, i[3] physical arm button,
// i[4] trusted lease refresh, i[5] independent authority + residual clearance,
// i[6] detected host restart, i[7] guard strobe. Only i[0] belongs to the host.
// cold is a trusted guard power-on clear; not an on-device power-loss circuit.
module retained(input clk,input [7:0] i,input cold,
 output [2:0] state,output drive,output rearm);
 reg [2:0] r;
 wire healthy=i[1] && i[2] && !i[6] && !cold;
 wire [1:0] remaining=r[1:0];
 wire live=|remaining;
 assign state=r;
 assign drive=healthy && live && i[0];
 assign rearm=healthy && i[7] && !live && r[2] && i[3] && i[5];
 always @(posedge clk) begin
   if (cold) r<=3'd0;
   else if (i[7]) begin
     if (!healthy) r<=3'd0;
     else if (live) r<=i[4] ? 3'd3 : {1'b0,remaining-2'd1};
     else if (rearm) r<=3'd3;
     else r<={i[5] && !i[3],2'd0};
   end
 end
endmodule
// Optional strict variant: one qualified strobe must arrive per independent
// observation frame. Missing or unhealthy frame clears without waiting for
// the *subordinate* guard strobe. The independent master must still sample.
// This is not an analog pulse catcher or proof of power-domain separation.
module firm(input clk,input [7:0] i,input cold,
 output [2:0] state,output drive,output rearm);
 wire inhibit=cold || !i[7] || !i[1] || !i[2] || i[6];
 retained downstream(.clk(clk),.i(i),.cold(inhibit),
   .state(state),.drive(drive),.rearm(rearm));
endmodule
