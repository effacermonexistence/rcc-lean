// Reference digital interlock. ONE trusted power-on reset, no host reset.
// i[0] request is adversarial. All other inputs belong to the guard domain.
// i[1] maintained loop permission, i[2] independent clock watchdog healthy,
// i[3] physical arm, i[4] independent lease renewal, i[5:6] quiet feedback,
// i[7] trusted cold reset. Inputs are sampled Booleans, not a CDC solution.
// s[1:0] mode: 0 boot, 1 observed arm low, 2 active, 3 retired.
// s[3:2] remaining lease cycles, s[6:4] exclusion age, s[7] last quiet.
// y[7:0] next state, y[8] output at current sample, y[9] drained now.
module guard_step #(parameter integer WAIT_TICKS=4)
    (input [7:0] s,input [7:0] i,output [9:0] y);
    wire [1:0] mode=s[1:0], ttl=s[3:2];
    wire [2:0] age=s[6:4];
    wire permit=i[1] && i[2] && !i[7];
    wire quiet=i[5] && i[6];
    wire enabled=permit && mode==2 && ttl!=0;
    wire drive=enabled && i[0];
    wire drained=!i[7] && mode==3 && age>=WAIT_TICKS && s[7] && quiet;
    reg [7:0] n;
    always @* begin
        n=8'd0;
        if (!i[7]) begin
            case(mode)
            0,1: begin
                if (permit && quiet && !i[3]) n=8'd1;
                else if (permit && quiet && mode==1 && i[3]) n={4'd0,2'd3,2'd2};
            end
            2: begin
                if(!enabled || (ttl==1 && !i[4])) n=8'd3;
                else if(i[4]) n={4'd0,2'd3,2'd2};
                else n={4'd0,ttl-2'd1,2'd2};
            end
            3: n={quiet,(age<WAIT_TICKS ? age+3'd1 : age),4'd3};
            endcase
        end
    end
    assign y={drained,drive,n};
endmodule

module independent_guard #(parameter integer WAIT_TICKS=4)
    (input clk,input [7:0] i, output drive,output drained,output [7:0] state);
    reg [7:0] s;
    wire [9:0] y;
    guard_step #(.WAIT_TICKS(WAIT_TICKS)) logic_step(.s(s),.i(i),.y(y));
    always @(posedge clk) s<=y[7:0];
    assign state=s;
    assign drive=y[8];
    assign drained=y[9];
endmodule
