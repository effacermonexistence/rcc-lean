module compare(input clk,input [7:0] i ,input cold,output aligned, output mismatch, output normal);
wire [2:0] a,b;
wire fa,fb,ka,kb;
spec one(.clk(clk),.i(i),.cold(cold),.state(a),.drive(fa),.rearm(ka));
impl two(.clk(clk),.i(i),.cold(cold),.state(b),.drive(fb),.rearm(kb));
assign aligned=(a==b);
assign mismatch=!aligned || (fa != !fb) || (ka!=kb);
assign normal=fa && fb;
endmodule
