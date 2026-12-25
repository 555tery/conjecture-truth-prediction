#include <cstdint>
#include <vector>
using U64=std::uint64_t;
extern "C" int native_gac(int n,const U64*input,int nt,const int*so,const int*sc,const int*ro,const std::uint8_t*r,U64*output,U64*probes){
 *probes=0;for(int i=0;i<n;++i){output[i]=input[i];if(!output[i])return 0;}
 bool changed=true;while(changed){changed=false;
  for(int t=0;t<nt;++t){(*probes)++;int a=so[t],k=so[t+1]-a;if(k<1)return -1;std::vector<U64> supports(k,0);bool found=false;
   for(int off=ro[t];off<ro[t+1];off+=k){bool ok=true;auto row=r+off;for(int j=0;j<k;++j){if(sc[a+j]<0||sc[a+j]>=n||row[j]>=64)return -2;if(!(output[sc[a+j]]&(U64(1)<<row[j]))){ok=false;break;}}
    if(!ok)continue;found=true;for(int j=0;j<k;++j)supports[j]|=U64(1)<<row[j];
   }
   if(!found)return 0;
   for(int j=0;j<k;++j){int i=sc[a+j];U64 q=output[i]&supports[j];if(!q)return 0;if(q!=output[i]){output[i]=q;changed=true;}}
  }
 }return 1;
}
