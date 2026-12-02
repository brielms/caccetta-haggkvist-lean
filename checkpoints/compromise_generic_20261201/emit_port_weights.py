"""Translate partner interval multipliers into signed finite-population bounds."""
from collections import defaultdict
from emit_budget_case import lookup_tree, triple_code


def port_table(cert):
    if cert["layer"]!="plain" or not cert["simple"]:
        raise ValueError("Partner intervals require the ordinary four-colour model")
    ports={}
    if cert["shared"]>=0:
        t=cert["shared"]
        ports["shared"]=(1,0,1,t,t)
    if cert["low"] is not None:
        ports["indegree"]=(1,4,2,cert["low"],cert["high"])
    for direction,group,low,high in cert["ports"]:
        ports[direction,group]=(1,group,1 if direction=="out" else 2,low,high)
    distinct=sorted(set(ports.values()))
    tables={p:defaultdict(lambda:[0,0]) for p in distinct}
    basic={}
    for side in ("equalities","inequalities"):
        ordinary=[]
        for record in cert[side]:
            ((colours,mask),tag),value=record
            if tag=="shared":
                p=ports["shared"];slot=int(value>=0);value=abs(value)
            elif tag in ("partner_lower","partner_upper"):
                p=ports["indegree"];slot=int(tag=="partner_upper")
            elif isinstance(tag,list) and tag[0] in ("port_lower","port_upper"):
                key,direction,group=tag
                p=ports[direction,group];slot=int(key=="port_upper")
            else:
                ordinary.append(record)
                continue
            if colours[0]!=p[0] or value<0:raise ValueError("Invalid interval multiplier")
            code=min(triple_code([colours[i] for i in perm],
                                 lambda i,j:(mask>>(3*perm[i]+perm[j]))&1)
                     for perm in ((0,1,2),(0,2,1)))
            tables[p][code][slot]+=value
        basic[side]=ordinary
    defs=[]
    for i,p in enumerate(distinct):
        fields=",".join(map(str,p))
        defs.append(f"def port{i} : Ports.Port := ⟨{fields}⟩")
        rows=sorted((code,f"⟨{lo},{hi}⟩") for code,(lo,hi) in tables[p].items())
        defs.append(f"private def portWeights{i} (code : Nat) : Ports.Weight := "+lookup_tree(rows))
    defs.append("def ports : List Ports.Port := ["+",".join(f"port{i}" for i in range(len(distinct)))+"]")
    select="default"
    for i in reversed(range(len(distinct))):
        select=f"if p=port{i} then portWeights{i} code else {select}"
    defs.append(f"def portWeights (code : Nat) (p : Ports.Port) : Ports.Weight := {select}")
    suffix="".join("_p"+"_".join(map(str,p)) for p in distinct)
    return dict(cert,**basic),suffix,"\n\n".join(defs)
