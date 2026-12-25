#include <algorithm>
#include <cmath>
#include <cstdint>
#include <vector>
using U64=std::uint64_t;
struct Factor{int scopeStart,k,rowStart;std::vector<int> valid;double logp;};
extern "C" int pair_score(int n,const U64*d,int nt,const int*so,const int*sc,const int*ro,const std::uint8_t*r,double*out,int*stats){
 std::vector<int> sizes;for(int i=0;i<n;++i){if(!d[i])return 1;sizes.push_back(__builtin_popcountll(d[i]));}
 double base=0.,correction=0.;std::vector<Factor> active;int pairs=0;bool zero=false;
 for(int t=0;t<nt;++t){int k=so[t+1]-so[t],a=so[t],b=ro[t];if(k<1)return 2;double den=1.;for(int j=0;j<k;++j){if(sc[a+j]>=n||sc[a+j]<0)return 3;den*=sizes[sc[a+j]];}
  std::vector<int> v;for(int off=b;off<ro[t+1];off+=k){bool ok=true;for(int j=0;j<k;++j)if(r[off+j]>=64||!(d[sc[a+j]]&(U64(1)<<r[off+j]))){ok=false;break;}if(ok)v.push_back(off);}
  if(v.empty()||v.size()>den)return 4;if(v.size()==den)continue;double l=std::log(v.size()/den);base+=l;active.push_back(Factor{a,k,b,std::move(v),l});
 }
 for(std::size_t i=0;i<active.size();++i)for(std::size_t j=i+1;j<active.size();++j){const auto& a=active[i];const auto& b=active[j];std::vector<std::pair<int,int>> shared;double den=1.;
  for(int x=0;x<a.k;++x)den*=sizes[sc[a.scopeStart+x]];
  for(int y=0;y<b.k;++y){int v=sc[b.scopeStart+y];bool inA=false;for(int x=0;x<a.k;++x)if(sc[a.scopeStart+x]==v){inA=true;if(sizes[v]>1)shared.emplace_back(x,y);break;}if(!inA)den*=sizes[v];}
  if(shared.empty())continue;pairs++;U64 joint=0;
  for(int x:a.valid)for(int y:b.valid){bool ok=true;for(auto [u,v]:shared)if(r[x+u]!=r[y+v]){ok=false;break;}joint+=ok;}
  if(joint>den)return 5;if(!joint)zero=true;else correction+=std::log(joint/den)-a.logp-b.logp;
 }out[0]=zero?-1e9:base+correction;out[1]=base;out[2]=correction;stats[0]=pairs;stats[1]=zero;return 0;
}
