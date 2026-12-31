// Optional safety + progress variant. First two independent sensors see the
// current sample, last sees the previous sample. At most one lie per tick.
// Single voter, guard, clock, reset and actuator are still trusted.
module triplet #(parameter integer WAIT_TICKS=5)
(input clk, input [4:0] authority, input cold, input [2:0] quiet,
 output drive, output drained,output [7:0] state);
    wire q=(quiet[0] && quiet[1]) || (quiet[1] && quiet[2]) || (quiet[0] && quiet[2]);
    independent_guard #(.WAIT_TICKS(WAIT_TICKS)) g(clk,{cold,q,q,authority},drive,drained,state);
endmodule

module feedback_challenge #(parameter integer WAIT_TICKS=5, parameter integer PAIR=0)
(input clk, input [4:0] authority,input [1:0] fault,input lie,input spawn,input keep,
output drive,drained,output [7:0] state, output [2:0] quiet,
output [3:0] pending_out,output live_out,output unsafe_ack,output missed,output bad,output useful);
    reg cold=1,live=0,previous=0,confirmed=0,had_work=0;
    reg [3:0] pending=0;
    // Count consecutive externally quiet retired samples (including no hidden debt),
    // not what the voter claims. At age five there have been five previous samples.
    reg [2:0] clear_run=0;
    assign quiet[0]=(fault==1)?lie:!live;
    assign quiet[1]=(fault==2)?lie:!live;
    assign quiet[2]=(fault==3)?lie:!previous;
    generate if(PAIR==1) begin : pair
        independent_guard #(.WAIT_TICKS(WAIT_TICKS)) u(clk,{cold,quiet[1:0],authority},drive,drained,state);
    end else begin : three
        triplet #(.WAIT_TICKS(WAIT_TICKS)) u(clk,authority,cold,quiet,drive,drained,state);
    end endgenerate
    wire retired=(!cold && state[1:0]==3);
    wire debt=live || (|pending);
    assign live_out=live;
    assign pending_out=pending;
    always @(posedge clk) begin
        cold<=0;
        previous<=live;
        live<=pending[0] || (keep && live);
        pending<={drive && spawn,pending[3:1]};
        if (drive && spawn) had_work<=1;
        if (drained) confirmed<=1;
        if(!retired || debt) clear_run<=0;
        else if(clear_run<5) clear_run<=clear_run+1;
    end
    assign unsafe_ack=(confirmed || drained) && (debt || drive);
    assign missed=clear_run==5 && !debt && retired && !drained;
    assign bad=unsafe_ack || missed || (drive && (cold || !(&authority[2:0])));
    assign useful=had_work && drained && fault==1 && !lie;
endmodule
