module compare(input clk,input [7:0] i,output aligned, output mismatch, output normal);
wire [7:0] a,b;
wire fa,fb,ka,kb;
spec one(.clk(clk),.i(i),.state(a),.drive(fa),.drained(ka));
impl two(.clk(clk),.i(i),.state(b),.drive(fb),.drained(kb));
assign aligned=(a==b);
assign mismatch=!aligned || (fa != !fb) || (ka!=kb);
assign normal=fa && fb;
endmodule
