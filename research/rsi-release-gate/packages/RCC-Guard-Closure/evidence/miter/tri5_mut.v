module compare(input clk,input [4:0] authority,input cold,input [2:0] quiet,output aligned, output mismatch, output normal);
wire [7:0] a,b;
wire fa,fb,ka,kb;
spec one(.clk(clk),.authority(authority),.cold(cold),.quiet(quiet),.state(a),.drive(fa),.drained(ka));
impl two(.clk(clk),.authority(authority),.cold(cold),.quiet(quiet),.state(b),.drive(fb),.drained(kb));
assign aligned=(a==b);
assign mismatch=!aligned || (fa != !fb) || (ka!=kb);
assign normal=fa && fb;
endmodule
