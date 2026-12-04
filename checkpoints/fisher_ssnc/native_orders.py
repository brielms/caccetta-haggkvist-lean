"""Enumerate saturated extensions of an induced four-cycle with two specified blockers.

The native kernel uses only arc domains, exact bit counts and integer determinants.
Run e.g. python native_orders.py --orders 9 10 --seconds 120, in the same directory
as pruned_orders.py. Positive profiles record arcs directed from the cycle.
"""
import argparse
import itertools
import json
import subprocess
import tempfile
from pathlib import Path

from pruned_orders import partitions


KERNEL = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

constexpr int N=12;
enum {Missing=1, Forward=2, Backward=4, Any=7};
using Mask=unsigned;
using Profile=array<int,4>;
using Pair=pair<Profile,Profile>;
using U64=uint64_t;
struct State { unsigned char dom[N][N]{}; };
struct Rows {
    Mask possibleOut[N]{}, possibleIn[N]{}, maybeMissing[N]{}, missing[N]{}, out[N]{}, in[N]{};
};
int n, limitSec;
vector<Profile> types;
vector<Mask> uniformSets;
long long profiles=0, nodes=0, uniformPrunes=0, detPrunes=0, leaves=0;
bool stopped=false, found=false, fast=false;
U64 compatible[47]{};
long long structural=0;
vector<unsigned> ternary;
vector<int> lookup;
vector<array<U64,64>> comparisons;
int chunks;
chrono::steady_clock::time_point startTime;

int pop(Mask x) { return __builtin_popcount(x); }
int flip(int d) { return (d&Missing)|((d&Forward)<<1)|((d&Backward)>>1); }
// Intersect the domain of (i,j), maintaining the transposed entry.
bool restrictPair(State& s,int i,int j,int allow,bool& changed) {
    int d=s.dom[i][j]&allow;
    if (!d) return false;
    if (s.dom[i][j]!=d) {
        s.dom[i][j]=d; s.dom[j][i]=flip(d); changed=true;
    }
    return true;
}
Rows masks(const State& s) {
    Rows r;
    for (int i=0;i<n;++i) for(int j=0;j<n;++j) if(i!=j) {
        int d=s.dom[i][j];
        Mask b=1u<<j;
        if(d&Forward) r.possibleOut[i]|=b;
        if(d&Backward) r.possibleIn[i]|=b;
        if(d&Missing) r.maybeMissing[i]|=b;
        if(d==Missing) r.missing[i]|=b;
        if(d==Forward) r.out[i]|=b;
        if(d==Backward) r.in[i]|=b;
    }
    return r;
}
bool propagate(State& s,Rows& r) {
    bool changed=true;
    while(changed) {
        changed=false; r=masks(s);
        for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(i!=j) {
            Mask candidates=r.possibleOut[i]&r.possibleIn[j];
            int allow=Any;
            if(!candidates) allow &= ~Missing;
            if(r.out[i]&r.in[j]) allow &= ~Backward;
            if(!restrictPair(s,i,j,allow,changed)) return false;
            if(s.dom[i][j]==Missing && pop(candidates)==1) {
                int k=__builtin_ctz(candidates);
                if(!restrictPair(s,i,k,Forward,changed) ||
                   !restrictPair(s,k,j,Forward,changed)) return false;
            }
        }
    }
    return true;
}
// A uniform measure on U excludes Gw=1 or its transpose if every column
// has at most as many possible wins as already-forced missing incidences.
bool uniformCertificate(const Rows& r,Mask u) {
    bool in=true,out=true;
    for(int j=0;j<n && (in||out);++j) {
        int missing=pop(u&r.missing[j]);
        if(pop(u&r.possibleIn[j])>missing) in=false;
        if(pop(u&r.possibleOut[j])>missing) out=false;
    }
    return in||out;
}
// Arc-domain upper and lower bounds allow mass to move from i to j whenever
// no other row can distinguish them in the required direction.
bool structuralExclusion(const Rows& r) {
    Mask full=(1u<<n)-1;
    for(int i=0;i<n;++i) {
        if(r.maybeMissing[i]==0) return true;
        for(int j=0;j<n;++j) if(i!=j) {
            Mask others=full^(1u<<i);
            Mask missingDiff=(~r.missing[i])&r.maybeMissing[j];
            if(!((missingDiff|(r.possibleIn[i]&~r.in[j]))&others) ||
               !((missingDiff|(r.possibleOut[i]&~r.out[j]))&others)) return true;
        }
    }
    return false;
}
// One bit per nonempty U. Cache all the U with |U cap wins| <= |U cap missing|.
// A ternary key is unique because the two masks are disjoint.
int columnBits(Mask wins,Mask miss) {
    int key=ternary[wins]+2*ternary[miss];
    if(lookup[key]!=-1) return lookup[key];
    array<U64,64> bits{};
    for(int k=0;k<chunks;++k) {
        U64 word=0;
        for(unsigned j=0;j<64;++j) {
            Mask u=64*k+j;
            if(u!=0 && pop(u&wins)<=pop(u&miss)) word|=U64(1)<<j;
        }
        bits[k]=word;
    }
    int slot=comparisons.size();comparisons.push_back(bits);lookup[key]=slot;
    return slot;
}
bool cachedCertificate(const Rows& r) {
    for(int rev=0;rev<=1;++rev) {
        int slots[N];
        for(int j=0;j<n;++j)
            slots[j]=columnBits(rev?r.possibleOut[j]:r.possibleIn[j],r.missing[j]);
        for(int k=0;k<chunks;++k) {
            U64 word=~U64(0);
            for(int j=0;word && j<n;++j) word&=comparisons[slots[j]][k];
            if(word) return true;
        }
    }
    return false;
}
Pair canonicalPair(Profile a, Profile b) {
    auto flipCycle=[](const Profile& p) {
        Profile t;
        for(int i=0;i<4;++i)t[i]=-p[(4-i)%4];
        return t;
    };
    Pair high={a,b};
    for(Pair p:{Pair{a,b},Pair{flipCycle(b),flipCycle(a)}}) for(int k=0;k<4;++k) {
        high=max(high,p);
        rotate(p.first.begin(),p.first.begin()+1,p.first.end());
        rotate(p.second.begin(),p.second.begin()+1,p.second.end());
    }
    return high;
}
int excess(const Profile& p,int sign) {
    return count(p.begin(),p.end(),sign)-count(p.begin(),p.end(),0);
}
void prepareTables(const Pair& fixed) {
    for(int i=0;i<(int)types.size();++i) for(int j=0;j<(int)types.size();++j) {
        auto a=types[i],b=types[j];
        // Globally choose the lexicographically least canonical blocker pair on
        // this particular cycle. At least one labeling of each graph attains it.
        bool smaller=(excess(a,1)>0 && excess(b,-1)>0 && canonicalPair(a,b)<fixed)
                  || (excess(b,1)>0 && excess(a,-1)>0 && canonicalPair(b,a)<fixed);
        if(!smaller) compatible[i]|=U64(1)<<j;
    }
    int states=1;for(int i=0;i<n;++i) states*=3;
    lookup.assign(states,-1);ternary.resize(1u<<n);
    for(Mask u=1;u<(1u<<n);++u) ternary[u]=3*ternary[u>>1]+(u&1u);
    chunks=(1u<<n)/64;
}

using Matrix=array<array<long long,N>,N>;
long long determinant(Matrix a) {
    long long sign=1, previous=1;
    for(int k=0;k<n-1;++k) {
        int pivot=k;
        while(pivot<n && a[pivot][k]==0) ++pivot;
        if(pivot==n) return 0;
        if(k!=pivot) { swap(a[k],a[pivot]); sign=-sign; }
        for(int i=k+1;i<n;++i) for(int j=k+1;j<n;++j) {
            __int128 numerator=(__int128)a[i][j]*a[k][k]-(__int128)a[i][k]*a[k][j];
            if(numerator%previous!=0) throw logic_error("nonintegral elimination");
            a[i][j]=(long long)(numerator/previous);
        }
        previous=a[k][k];
    }
    return sign*a[n-1][n-1];
}
// At least-order failure G is nonsingular: a kernel vector lets a positive
// solution of Gw=1 be moved to the boundary while keeping every row strict.
bool hasEqualizers(const Rows& r) {
    Matrix a{};
    for(int i=0;i<n;++i) for(int j=0;j<n;++j)
        a[i][j]=((r.out[i]>>j)&1) ? 1 : -int((r.missing[i]>>j)&1);
    long long d=determinant(a);
    if(d==0) return false;
    for(int rev=0;rev<=1;++rev) {
        if(rev) for(int i=0;i<n;++i) for(int j=0;j<i;++j) swap(a[i][j],a[j][i]);
        for(int j=0;j<n;++j) {
            Matrix b=a;
            for(int i=0;i<n;++i) b[i][j]=1;
            long long numerator=determinant(b);
            if((d>0 && numerator<d)||(d<0 && numerator>d)) return false;
        }
    }
    return true;
}
bool expired() {
    return limitSec>0 && chrono::duration<double>(chrono::steady_clock::now()-startTime).count()>limitSec;
}
void explore(State s) {
    ++nodes;
    if((nodes&511)==0 && expired()) { stopped=true; return; }
    Rows r;
    if(!propagate(s,r)) return;
    if(fast) {
        if(structuralExclusion(r)) { ++structural; return; }
        if(cachedCertificate(r)) { ++uniformPrunes; return; }
    } else for(Mask u:uniformSets) if(uniformCertificate(r,u)) {++uniformPrunes;return;}
    int x=-1,y=-1,best=4;
    for(int i=4;i<n;++i) for(int j=i+1;j<n;++j) {
        int size=pop(s.dom[i][j]);
        if(size>1 && size<best) { x=i; y=j; best=size; }
    }
    if(x<0) {
        ++leaves;
        if(!hasEqualizers(r)) { ++detPrunes;return; }
        found=true;
        cerr<<"candidate";
        for(int i=0;i<n;++i) cerr<<" "<<r.out[i];
        cerr<<endl;
        return;
    }
    int original=s.dom[x][y];
    for(int d:{Missing,Forward,Backward}) if(original&d) {
        State child=s; bool change=false;
        restrictPair(child,x,y,d,change);
        explore(child);
        if(stopped||found) return;
    }
}
void setProfile(State& s,int vertex,const Profile& p) {
    bool changed=false;
    for(int i=0;i<4;++i)
        if(!restrictPair(s,i,vertex,p[i]==1?Forward:p[i]==-1?Backward:Missing,changed))
            throw logic_error("conflicting fixed profile");
}
void profilesFrom(State s,int v,int first,U64 allowed) {
    if(v==n) { ++profiles; explore(s); return; }
    // Permuting vertices other than the cycle and its two blockers preserves
    // feasibility. Every multiset of their profiles has this sorted labeling.
    for(int j=first;j<(int)types.size();++j) {
        if(fast && !(allowed&(U64(1)<<j))) continue;
        State child=s; setProfile(child,v,types[j]);
        profilesFrom(child,v+1,j,fast?allowed&compatible[j]:allowed);
        if(stopped||found) return;
    }
}
int main(int argc,char**argv) {
    if(argc!=11 && argc!=12) return 2;
    fast=(argc==12 && atoi(argv[11])!=0);
    n=atoi(argv[1]); limitSec=atoi(argv[2]);
    if(n<6||n>N) return 2;
    Profile first{},second{};
    for(int i=0;i<4;++i) { first[i]=atoi(argv[3+i]); second[i]=atoi(argv[7+i]); }
    for(int code=0;code<81;++code) {
        int q=code; Profile p{};
        for(int i=0;i<4;++i) { p[i]=q%3-1; q/=3; }
        bool ok=true;
        for(int i=0;i<4;++i) if(p[i]==-1 && p[(i+1)%4]==1) ok=false;
        if(ok) types.push_back(p);
    }
    for(int size=1;size<=n;++size) for(Mask u=1;u<(1u<<n);++u)
        if(pop(u)==size) uniformSets.push_back(u);
    State root;
    for(int i=0;i<n;++i) for(int j=0;j<n;++j) if(i!=j) root.dom[i][j]=Any;
    bool change=false;
    for(int i=0;i<4;++i) {
        restrictPair(root,i,(i+1)%4,Forward,change);
        restrictPair(root,i,(i+2)%4,Missing,change);
    }
    setProfile(root,4,first); setProfile(root,5,second);
    startTime=chrono::steady_clock::now();
    U64 allowed=~U64(0);
    if(fast) {
        prepareTables({first,second});
        int a=find(types.begin(),types.end(),first)-types.begin();
        int b=find(types.begin(),types.end(),second)-types.begin();
        if(a==int(types.size()) || b==int(types.size())) return 2;
        allowed=compatible[a]&compatible[b];
    }
    profilesFrom(root,6,0,allowed);
    cout<<(found?"candidate":stopped?"timeout":"unsat")<<" "<<types.size()<<" "<<profiles<<" "
        <<nodes<<" "<<uniformPrunes<<" "<<leaves<<" "<<detPrunes<<" "<<structural<<endl;
}
"""


def run(orders, seconds, output, fast, cases):
    with tempfile.TemporaryDirectory() as scratch, Path(output).open("w") as results:
        cpp = Path(scratch) / "extensions.cpp"
        exe = Path(scratch) / "extensions"
        cpp.write_text(KERNEL)
        subprocess.run(["g++", "-std=c++17", "-O3", "-march=native", str(cpp), "-o", str(exe)], check=True)
        pairs = partitions()
        for n, (pos, neg) in itertools.product(orders, (pairs[i] for i in cases)):
            cmd = [str(exe), str(n), str(seconds), *map(str, pos), *map(str, neg), str(int(fast))]
            finished = subprocess.run(cmd, capture_output=True, text=True, check=True)
            status, *numbers = finished.stdout.split()
            fields = ("types", "profiles", "nodes", "uniform_prunes", "leaves", "det_prunes", "structural")
            r = dict(n=n, pos=pos, neg=neg, status=status, fast=fast, **dict(zip(fields, map(int, numbers))))
            if status == "candidate":
                r["rows"] = list(map(int, finished.stderr.split()[1:]))
            print(json.dumps(r), file=results, flush=True)
            print(r, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--orders", type=int, nargs="+", default=[9, 10])
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--out", default="native_orders.jsonl")
    parser.add_argument("--fast", action="store_true")
    parser.add_argument("--cases", type=int, nargs="+", default=list(range(15)))
    args = parser.parse_args()
    run(args.orders, args.seconds, args.out, args.fast, args.cases)
