"""Emit local arithmetic certificates for five pairs of adjacent zero-return maxima."""
import argparse
import json
from pathlib import Path


def seq(values):
    return "!["+",".join(map(str,values))+"]"


def fs(cells):
    return "({"+",".join(map(str,cells))+"} : Finset Index)"


def model(t):
    pop=[t,17-t,18-t,t-2,t+1,18-t,1,1]
    word=((0,0),(0,3),(2,0),(2,2),(3,3),(3,2))
    allowed={(a,b) for a in range(6) for b in range(6)
             if all((i,j) not in ((0,3),(2,0)) for i,j in zip(word[a],word[b]))}
    allowed.add((6,7))
    for c,pair in enumerate(word):
        for j,color in enumerate(pair):
            if color==0:allowed.add((6+j,c))
            if color==3:allowed.add((c,6+j))
    return pop,allowed


def emit(t,source,dest,duals=False):
    data=json.loads(source.read_text());pop,allowed=model(t)
    w=[[0]*8 for _ in pop];p=[-20]*8
    for key,v in data["prices"]:
        if key[0]=="pop":p[key[1]]+=round(100000*v)
        else:w[key[1]][key[2]]=round(100000*v)
    assert sum(a*b for a,b in zip(pop,p))>0
    gates={}
    for key,dual in data["used"]:
        _,(c,P),idx=key
        gates.setdefault((c,tuple(P)),set()).add(idx)
    lines=["import checkpoints.compromise_eighteen_20261202.low19.CellSpec","",
           f"namespace CH.CompromiseEighteen.Low19.Overlap{t}","open Finset","set_option maxHeartbeats 0",
           "set_option maxRecDepth 10000","",f"def pop : Index → ℕ := {seq(pop)}",
           f"def price : Index → ℤ := {seq(p)}",f"def weight : Index → Index → ℤ := {seq([seq(row) for row in w])}","",
           "theorem mass : 0<∑ j, price j*(pop j:ℤ) := by decide",""]
    def linear(vec,sym):
        return " + ".join(f"({a}:ℤ)*({sym} {j}:ℤ)" for j,a in enumerate(vec) if a) or "(0:ℤ)"
    # Construct an arithmetic theorem per color. Only the finite, inhabited
    # outgoing supports get their own branches and their actually used cuts.
    for c in range(8):
        hyp='_H' if c in (6,7) and not any(w[c]) and not any(r[c] for r in w) else 'H'
        lines += [f"theorem local{c} (o i : Index → ℕ) ({hyp} : Profile pop {c} o i) :",
           f"    ({p[c]}:ℤ)+({linear(w[c],'o')})≤{linear([r[c] for r in w],'i')} := by"]
        if c in (6,7) and not any(w[c]) and not any(r[c] for r in w):
            assert p[c]<=0
            lines+=["  decide",""];continue
        lines += ["  have d := H.degree","  have h := H.ceiling",
                  "  rw [sum8] at d h"]
        for j in range(8):
            lines+=[f"  have cap{j} := H.apart {j}",f"  norm_num [pop,Matrix.cons_val_succ] at cap{j}"]
            if (c,j) not in allowed:
                lines += [f"  have o{j} := H.noOut {j} (by decide)"]
            elif c>=6 or j>=6:
                lines += [f"  have o{j} := H.yesOut {j} (by decide) (by decide)",f"  change o {j}={pop[j]} at o{j}"]
            if (j,c) not in allowed:
                lines += [f"  have i{j} := H.noIn {j} (by decide)"]
            elif c>=6 or j>=6:
                lines += [f"  have i{j} := H.yesIn {j} (by decide) (by decide)",f"  change i {j}={pop[j]} at i{j}"]
        fixed=[j for j in range(8) if (c,j) in allowed and (j>=6 or c>=6)]
        unknown=[j for j in range(6) if (c,j) in allowed and c<6]
        def branch(tail,P,space):
            if sum(pop[j]-(j==c) for j in P+tail)<18:
                if duals:lines.append(space+"exfalso")
                lines.append(space+"omega");return
            if tail:
                j=tail[0]
                lines.append(space+f"by_cases z{j} : o {j}=0")
                lines.append(space+"·")
                branch(tail[1:],P,space+"  ")
                lines.append(space+"·")
                branch(tail[1:],P+[j],space+"  ")
                return
            active=gates.get((c,tuple(sorted(P))),())
            if duals:
                from local_dual import local_proof
                contradiction,multipliers=local_proof(pop,allowed,t,c,P,active,data['cuts'],
                    w[c]+[-r[c] for r in w],-p[c])
                new_tags={tag for tag,_,_ in multipliers if tag}
                for kind,v in sorted(new_tags):
                    if kind=='present':lines.append(space+f'have pos{v} : 1≤o {v} := by omega')
                    if kind=='upper':
                        j=v%8;sym='o' if v<8 else 'i'
                        lines.append(space+f'have ub{v} : {sym} {j}≤{pop[j]-(j==c)} := by omega')
                active=[v for kind,v in new_tags if kind=='gate']
            for idx in sorted(active):
                A,B,d=data["cuts"][idx];assert d==18
                inside='1' if c in B else '0'
                at=" + ".join(f"o {j}" for j in A)
                bs=" + ".join(f"i {j}" for j in B)
                lines.append(space+f"have cut{idx} := H.gate {fs(B)} {fs(A)} (by decide)")
                lines.append(space+f"have g{idx} : 2*({at})+3*({bs})+55+3*{inside}≤{3*sum(pop[j] for j in B)} := by")
                lines.append(space+f"  have hit : 0<({at}) := by omega")
                lines.append(space+f"  norm_num [Finset.sum_insert,Finset.mem_insert,Matrix.cons_val_succ,pop] at cut{idx}")
                lines.append(space+f"  omega")
            if duals:
                terms=[f'(Nat.mul_le_mul_left {mult} {name})' if mult!=1 else name for _,name,mult in multipliers]
                while len(terms)>1:
                    terms=[f'(Nat.add_le_add {a} {b})' for a,b in zip(terms[::2],terms[1::2])]+(terms[-1:] if len(terms)%2 else [])
                lines.append(space+f'have combined := Int.ofNat_le.mpr {terms[0]}')
                lines.append(space+'push_cast at combined')
                lines.append(space+'linarith only [combined]')
            else:lines.append(space+"omega")
        branch(unknown,fixed,"  ");lines += [""]
    lines += ["theorem valid (c : Index) (o i : Index → ℕ) (H : Profile pop c o i) :",
              "    price c+(∑ j, weight c j*(o j:ℤ))≤∑ j, weight j c*(i j:ℤ) := by",
              "  fin_cases c"]
    for c in range(8):
        if c in (6,7) and not any(w[c]) and not any(r[c] for r in w):
            lines+=["  · simp [sum8,price,weight]"]
        else:lines+=[f"  · simpa [sum8,price,weight,Matrix.cons_val_succ] using local{c} o i H"]
    lines+=["",f"end CH.CompromiseEighteen.Low19.Overlap{t}",""]
    dest.write_text("\n".join(lines))


if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("pattern");ap.add_argument("dest",type=Path)
    ap.add_argument('--duals',action='store_true');a=ap.parse_args()
    a.dest.mkdir(parents=True,exist_ok=True)
    for t in range(7,12):emit(t,Path(a.pattern.format(t=t)),a.dest/f"Overlap{t}.lean",a.duals)
