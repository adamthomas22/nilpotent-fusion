// gaps-integral.m : two subgroups whose unipotent fusion was missing from the
// earlier stages, through the torus search and integral models of integral.m:
//   1 A1G2 < F4 (p >= 3)      2 A2G2 < E6 (every p, in particular p = 2)
// Cases from NF_CASES.  Rows: ROW (nilpotent) and UROW (unipotent).
load "core.m";
load "data.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";
load "torus.m";
load "chevalley.m";
load "unipotent.m";
load "ufactor.m";
load "product.m";
load "integral.m";

which := [ StringToInteger(x) : x in Split(GetEnv("NF_CASES"), ",") ];
OwnQ := AssociativeArray(); OwnUQ := AssociativeArray(); OwnForm := AssociativeArray();
for t in ["A1","A2","G2"] do OwnQ[t] := NFQSetup(t); OwnUQ[t] := NFUQSetup(OwnQ[t]); end for;

// <G, name, types, highest weights of Lie(G)|X, of V_min|X, primes, order of the simple roots in the torus search>
cases := [*
    <"F4", "A1.G2", ["A1","G2"], [ [[2],[0,0]], [[0],[0,1]], [[4],[1,0]] ], [ [[2],[1,0]], [[4],[0,0]] ],
        [3,5,7,11,13,17,19], [2,3,1,4]>,
    <"E6", "A2.G2", ["A2","G2"], [ [[1,1],[0,0]], [[0,0],[0,1]], [[1,1],[1,0]] ], [ [[1,0],[1,0]], [[0,2],[0,0]] ],
        [2,3,5,7,11,13], [4,2,3,5,1,6]>
*];

for ic in which do
    cs := cases[ic];
    Q := NFQSetup(cs[1]); UQ := NFUQSetup(Q);
    QXs := [ OwnQ[t] : t in cs[3] ];
    PQ, facs := NFProductQ(QXs);
    aW := &cat[ NFProductWeights(QXs, hw) : hw in cs[4] ];
    vW := &cat[ NFProductWeights(QXs, hw) : hw in cs[5] ];
    assert #aW eq Q`n and #vW eq Nrows(Q`VQ[1]);
    t0 := Cputime();
    embs, nraw := NFTorusSearchW(Q, PQ, aW, vW, cs[7]);
    printf "%o < %o: %o torus embeddings (%o before the checks), %o s\n", cs[2], cs[1], #embs, nraw, Cputime(t0);
    if #embs eq 0 then continue; end if;
    printf "  first embedding r = %o\n", embs[1][1];
    NFRunIntegral(Q, UQ, PQ, facs, embs[1], cs[1], cs[2], cs[6], OwnUQ, OwnForm);
end for;
quit;
