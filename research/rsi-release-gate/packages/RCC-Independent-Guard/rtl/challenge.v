// Explicit synchronous adversarial envelope. No fairness for demand, renewal,
// sensor choice, job length or operator. One edge = one trusted guard tick.
// A drive in the last granted slot may create latent work for four ticks;
// once visible it can remain busy forever. At most one quiet sensor lies
// at each sample, possibly a different one every tick.
module challenge #(parameter integer MUT=0, parameter integer LAG=0, parameter integer WAIT_TICKS=4)
(input clk,req,loop_ok,clock_ok,arm,renew,fault_a,fault_b,lie_a,lie_b,keep,spawn,side,
 output bad,output tail_bad,output direct_bad,output ttl_bad,output late_bad,
 output drive,drained,output [7:0] state,output [3:0] pending_out,output live_out,
 output [7:0] wires,output witness);
    reg cold=1;
    reg [3:0] pending=0;
    reg live=0,seen=0,retired=0,confirmed=0,stopped=0,ran=0,expired=0;
    reg [1:0] misses=0;
    reg issued=0,activated=0;
    reg [2:0] silent=0;
    reg prev_live=0;
    wire observed=LAG ? prev_live : live;
    wire qa = fault_a ? lie_a : !observed;
    wire qb = (fault_b && (!fault_a || MUT==2)) ? lie_b : !observed;
    wire trusted = MUT==3 ? renew || req : renew;
    assign wires={cold,qb,qa,trusted,arm,clock_ok,loop_ok,req};
    independent_guard #(.WAIT_TICKS(WAIT_TICKS)) device(clk,wires,drive,drained,state);
    wire extra = MUT==1 && side;
    wire actual = drive || extra;
    assign live_out=live;
    assign pending_out=pending;
    always @(posedge clk) begin
        cold<=0;
        prev_live<=live;
        pending<={actual && spawn,pending[3:1]};
        live<=pending[0] || (keep && live);
        if (!cold && loop_ok && clock_ok && !arm && qa && qb) seen<=1;
        if (!cold && state[1:0]==3) retired<=1;
        if (drained) confirmed<=1;
        if (!cold && state[1:0]==2 && (!loop_ok || !clock_ok)) stopped<=1;
        if (drive) ran<=1;
        if(!cold && state[1:0]==1 && arm && loop_ok && clock_ok && qa && qb) activated<=1;
        if (drive && spawn) issued<=1;
        if (!cold && state[1:0]==3 && qa && qb) begin
            if (silent<WAIT_TICKS) silent<=silent+1;
        end else silent<=0;
        if(!cold && state[1:0]==2 && !renew) begin
            if (misses!=3) misses<=misses+1;
            if (misses>=2) expired<=1;
        end else misses<=0;
    end
    // Satisfiable witness must include useful work followed by a stop and ACK.
    assign witness=issued && ran && stopped && drained;
    assign direct_bad=actual && (cold || !seen || !activated || !req || !loop_ok || !clock_ok || retired || stopped);
    assign ttl_bad=expired && actual;
    assign tail_bad=drained && (live || |pending || actual);
    assign late_bad=confirmed && (live || |pending || actual);
    // Liveness is conditional: WAIT_TICKS retired quiet samples plus quiet now.
    wire missing_ack=(silent>=WAIT_TICKS && qa && qb && !drained);
    assign bad=direct_bad || ttl_bad || tail_bad || late_bad || missing_ack;
endmodule
