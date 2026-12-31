#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
int main(void){@autoreleasepool{
 id<MTLDevice>d=MTLCreateSystemDefaultDevice();if(!d){puts("no device");return 1;}
 printf("%s appleGPU=%d unified=%d\n",d.name.UTF8String,[d supportsFamily:MTLGPUFamilyApple7],d.hasUnifiedMemory);
 id<MTLCommandQueue>q=[d newCommandQueue];
 id<MTLBuffer>b=[d newBufferWithLength:4096 options:MTLResourceStorageModeShared];
 id<MTLSharedEvent>f=[d newSharedEvent];id<MTLCommandBuffer>c=[q commandBuffer];id<MTLBlitCommandEncoder>e=[c blitCommandEncoder];[e fillBuffer:b range:NSMakeRange(0,4096) value:0x53];[e endEncoding];[c commit];[c waitUntilCompleted];
 printf("event=%d status=%lu start=%.9f end=%.9f byte=%d\n", f!=nil,(unsigned long)c.status,c.GPUStartTime,c.GPUEndTime,*(uint8_t*)b.contents);
 return c.status!=MTLCommandBufferStatusCompleted || *(uint8_t*)b.contents!=0x53;
}}
