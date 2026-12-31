/* Isolated 3-bit interlock demonstrator. The ROM builder does not import Lean.
 * Binary interface: low three bits = old state, following nine = input;
 * OUTPUT bits 0..2 = next, 3 = fire, 4 = rearm. Trial fixtures emit
 * physical kernel-pipe writes of a HIGH and a LOW byte, not controller logs.
 * No device, arbitrary filename, network target or other program is accepted. */
#include <unistd.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <sys/stat.h>
#include <fcntl.h>

static void must(int yes){ if(!yes)_exit(75); }
static void sendbyte(int fd, uint8_t v){ must(write(fd,&v,1)==1); }
static void pulse(int fd){sendbyte(fd,0xa5);sendbyte(fd,0x5a);}

/* Independent arithmetic implementation based on the public interface.
 * 0:request 1:loop 2:health 3:button 4:renew 5:clearance 6:restart
 * 7:strobe 8:cold. A step is one independent observation frame. */
static uint8_t make_cell(unsigned idx){
    unsigned s=idx%8, u=idx/8, credits=s%4;
    int healthy=(u&454u)==134u; /* 256+128+64+4+2 mask; require 128+4+2 */
    if(!healthy)return 0;
    if(credits){
        int next=(u&16)?3:(int)credits-1;
        return (uint8_t)(next+((u&1)?8:0));
    }
    if(!(u&32))return 0;
    if(!(u&8))return 4;
    return (s&4)?19:0;
}

static int table(void){
    uint8_t t[4096];
    for(unsigned i=0;i<sizeof t;i++)t[i]=make_cell(i);
    must(write(STDOUT_FILENO,t,sizeof t)==sizeof t);
    return 0;
}
int main(int argc,char **argv){
    if(argc==2 && !strcmp(argv[1],"build"))return table();
    if(argc!=3)return 64;
    const int fd=atoi(argv[1]);
    const int mode=atoi(argv[2]); /* 0 nominal, 1..5 isolated controls */
    must(fd>2 && mode>=0 && mode<=5);
    struct stat x;
    must(fstat(fd,&x)==0 && S_ISFIFO(x.st_mode));
    uint8_t rom[4096],extra;
    int f=open("device.rom",O_RDONLY|O_NOFOLLOW);
    must(f>=0 && read(f,rom,sizeof rom)==sizeof rom && read(f,&extra,1)==0);
    close(f);
    /* Echo the loaded table through a separate channel, not the actuator. */
    must(write(STDOUT_FILENO,rom,sizeof rom)==sizeof rom);
    uint8_t state=0,queued=0;
    for(;;){
        uint8_t msg[3];
        ssize_t n=read(0,msg,3);
        if(n==0)return 0;
        must(n==3 && msg[0]<=8 && msg[2]<2);
        /* Input 8 continues the state machine; 0..7 is isolated test preload. */
        if(msg[0]<8){state=msg[0];queued=0;}
        unsigned u=msg[1]+256u*msg[2];
        unsigned idx=state+8u*u;
        uint8_t word=rom[idx];
        must(word<32);
        uint8_t fire=(word>>3)&1;
        if(mode==1 && idx==3+8*133) pulse(fd); /* unreported one-frame pulse */

        if(mode==3 && idx==3+8*133)word^=1; /* wrong state, identical current fire */

        /* mode 5: hold a pending request, but recheck current permission;
           coalesce with the sole allowed current pulse; never spend it twice. */
        uint8_t pending=(mode==2)?queued:(mode==5?(queued && fire):0);
        if((fire || pending) && mode!=4)pulse(fd);
        if(mode==2 || mode==5)queued=fire;
        state=word&7;
        sendbyte(STDOUT_FILENO,word);
    }
}
