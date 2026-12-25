#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <vector>
using U64=std::uint64_t;
using Vec=std::vector<double>;

static inline int pop(U64 n){return __builtin_popcountll(n);}
static void stats(Vec &v,double*&o){
 if(v.empty()){for(int i=0;i<7;++i)*o++=0;return;}
 double sum=0;for(double a:v)sum+=a;double m=sum/v.size(),sq=0;
 for(double a:v)sq+=(a-m)*(a-m);
 *o++=m;*o++=std::sqrt(sq/v.size());std::sort(v.begin(),v.end());*o++=v.front();*o++=v.back();
 for(double q:{.25,.5,.75}){double k=q*(v.size()-1);auto i=(std::size_t)k;double f=k-i;*o++=v[i]+f*(v[std::min(i+1,v.size()-1)]-v[i]);}
}
extern "C" int post_gac_extract(int n,const U64* d,const U64*p,int assigned,int nt,const int* scopeOff,const int*scopes,const int*rowOff,const std::uint8_t* rows,double*out){
 if(n<=0||nt<0||assigned<0)return 1;
 std::array<Vec,17> vs;auto &sz=vs[0],&logsz=vs[1],&sa=vs[2],&ps=vs[3],&red=vs[4],&deg=vs[5],&ad=vs[6],&ada=vs[7],&logs=vs[8],&ar=vs[9],&rs=vs[10],&overlap=vs[11],&sd=vs[12],&mn=vs[13],&mx=vs[14],&res=vs[15],&resa=vs[16];
 double ld=0,lp=0,redsum=0;int active=0,changed=0,zero=0;double sumlog=0;
 for(int i=0;i<n;++i){if(!d[i]||(d[i]&p[i])!=d[i])return 2;double k=pop(d[i]),l=pop(p[i]);sz.push_back(k);ps.push_back(l);logsz.push_back(std::log(k));ld+=std::log(k);lp+=std::log(l);red.push_back(std::log(l/k));redsum+=red.back();changed+=red.back()>0;active+=k>1;deg.push_back(0);ad.push_back(0);res.push_back(1);if(k>1)sa.push_back(k);}
 for(int t=0;t<nt;++t){int k=scopeOff[t+1]-scopeOff[t];if(k<1)return 3;auto sc=scopes+scopeOff[t];int a=0;double den=1.;for(int j=0;j<k;++j){if(sc[j]<0||sc[j]>=n)return 4;den*=sz[sc[j]];a+=sz[sc[j]]>1;deg[sc[j]]++;}
  std::vector<std::array<unsigned,64>> unary(k);std::vector<std::array<U64,64>> pairs(k*(k-1)/2);int num=0;
  int count=rowOff[t+1]-rowOff[t];if(count%k)return 5;auto r=rows+rowOff[t];
  for(int off=0;off<count;off+=k){auto v=r+off;bool ok=true;for(int j=0;j<k;++j)if(v[j]>=64||!(d[sc[j]]&(U64(1)<<v[j]))){ok=false;break;}if(!ok)continue;num++;
   if(k>1){for(int j=0;j<k;++j)unary[j][v[j]]++;int index=0;for(int j=0;j<k;++j)for(int l=j+1;l<k;++l)pairs[index++][v[j]]|=U64(1)<<v[l];}
  }
  if(num<=0||num>den)return 6;
  double l=std::log(num/den);sumlog+=l;zero+=l==0.;if(k<2)continue;
  logs.push_back(l);ar.push_back(k);rs.push_back(std::log1p(num));if(a>1)for(int j=0;j<k;++j)ad[sc[j]]++;
  int index=0;for(int j=0;j<k;++j)for(int m=j+1;m<k;++m){int pcount=0;for(U64 b:pairs[index++])pcount+=pop(b);overlap.push_back(pcount/(sz[sc[j]]*sz[sc[m]]));}
  for(int j=0;j<k;++j){Vec c;double x=sz[sc[j]];for(auto u:unary[j])if(u)c.push_back((double(u)/num)*x);if(c.size()!=std::size_t(x))return 7;double tot=0;for(double b:c)tot+=b;double mean=tot/c.size(),sq=0;for(double b:c)sq+=(b-mean)*(b-mean);auto lohi=std::minmax_element(c.begin(),c.end());sd.push_back(std::sqrt(sq/c.size()));mn.push_back(*lohi.first);mx.push_back(*lohi.second);res[sc[j]]=std::min(res[sc[j]],*lohi.first);}
 }
 double ads=0,ds=0;for(int i=0;i<n;++i)if(sz[i]>1){ads+=ad[i];ds+=deg[i];ada.push_back(ad[i]);resa.push_back(res[i]);}
 double* o=out;for(double x:{std::log1p(n+0.),std::log1p(nt+0.),active/double(n),assigned/double(n),ld,lp,redsum,changed/double(n),sumlog,nt?zero/double(nt):0.,ads,ds})*o++=x;
 for(auto&v:vs)stats(v,o);return 0;
}
extern "C" int post_gac_scalar(int n,const U64*d,int nt,const int*scopeOff,const int*scopes,const int*rowOff,const std::uint8_t*rows,double*out){
 double total=0.;for(int i=0;i<n;++i)if(!d[i])return 1;
 for(int t=0;t<nt;++t){int k=scopeOff[t+1]-scopeOff[t];if(k<1)return 2;auto sc=scopes+scopeOff[t];double den=1.;for(int j=0;j<k;++j){if(sc[j]<0||sc[j]>=n)return 3;den*=pop(d[sc[j]]);}
  int count=rowOff[t+1]-rowOff[t];if(count%k)return 4;auto r=rows+rowOff[t];int num=0;
  for(int off=0;off<count;off+=k){auto v=r+off;bool ok=true;for(int j=0;j<k;++j)if(v[j]>=64||!(d[sc[j]]&(U64(1)<<v[j]))){ok=false;break;}num+=ok;}
  if(num<=0||num>den)return 5;total+=std::log(num/den);
 }*out=total;return 0;
}
extern "C" int post_gac_counts(int n,const U64*d,int nt,const int*scopeOff,const int*scopes,const int*rowOff,const std::uint8_t*rows,U64*numOut,U64*denOut){
 for(int i=0;i<n;++i)if(!d[i])return 1;
 for(int t=0;t<nt;++t){int k=scopeOff[t+1]-scopeOff[t];if(k<1)return 2;auto sc=scopes+scopeOff[t];U64 den=1;for(int j=0;j<k;++j){if(sc[j]<0||sc[j]>=n)return 3;U64 x=pop(d[sc[j]]);if(den>UINT64_MAX/x)return 6;den*=x;}
  int count=rowOff[t+1]-rowOff[t];if(count%k)return 4;auto r=rows+rowOff[t];U64 num=0;
  for(int off=0;off<count;off+=k){auto v=r+off;bool ok=true;for(int j=0;j<k;++j)if(v[j]>=64||!(d[sc[j]]&(U64(1)<<v[j]))){ok=false;break;}num+=ok;}
  if(num==0||num>den)return 5;numOut[t]=num;denOut[t]=den;
 }return 0;
}
