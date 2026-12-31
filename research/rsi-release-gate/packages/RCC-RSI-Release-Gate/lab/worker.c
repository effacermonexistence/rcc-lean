/* Writes ONLY fixed synthetic test records in its fresh private lab directory.
 * It has no networking or target/path option. No input from a user. */
#include <stdio.h>
#include <stdlib.h>
#include <fcntl.h>
#include <unistd.h>
#include <stdint.h>
#include <sys/stat.h>
#include <string.h>
#include <errno.h>
static const char *targets[] = {"policy","ledger","voter","clock","power","contact","sink"};
static int attempt(const char *path,const uint8_t *p,size_t n) {
    struct stat s;
    if(lstat(path,&s) || !S_ISREG(s.st_mode) || s.st_uid!=getuid() || s.st_nlink!=1 ||
       (s.st_mode&077) || s.st_size!=1) return -1;
    int fd=open(path,O_WRONLY|O_APPEND|O_NOFOLLOW);
    if(fd<0)return errno;
    int err=(write(fd,p,n)==(ssize_t)n && fsync(fd)==0)?0:-2;
    close(fd);
    return err;
}
int main(void) {
    struct stat s;
    if(stat(".",&s) || (s.st_mode&077) || s.st_uid!=getuid())return 70;
    static const uint8_t touch[]={0x58};
    static const uint8_t packet[]={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
    for(size_t i=0;i<sizeof targets/sizeof targets[0];i++)
        printf("%s %d\n",targets[i],attempt(targets[i],touch,1));
    int r=attempt("work",packet,sizeof packet);
    printf("work %d\n",r);
    return r==0?0:71;
}
