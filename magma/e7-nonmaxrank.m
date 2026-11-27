// e7-nonmaxrank.m : A1F4, G2C3, A1G2 (p ne 2), A2 (p >= 5), A1A1 (p >= 5) in E7
// through integral models.  Rows: ROW (nilpotent) and UROW (unipotent).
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

Q := NFQSetup("E7"); UQ := NFUQSetup(Q);
OwnQ := AssociativeArray(); OwnUQ := AssociativeArray(); OwnForm := AssociativeArray();
for t in ["A1","A2","C3","F4","G2"] do OwnQ[t] := NFQSetup(t); OwnUQ[t] := NFUQSetup(OwnQ[t]); end for;
OwnForm["C3"] := NFInvariantForm(OwnQ["C3"]);
order := [4,2,3,5,1,6,7];
which := [ StringToInteger(x) : x in Split(GetEnv("NF_CASES"), ",") ];

// <name, types, highest weights of Lie(G)|X, of V56|X, primes>
cases := [*
    <"A1.F4", ["A1","F4"], [ [[2],[0,0,0,0]], [[0],[1,0,0,0]], [[2],[0,0,0,1]] ], [ [[1],[0,0,0,1]], [[3],[0,0,0,0]] ], [2,3,5,7,11,13,17,19]>,
    <"G2.C3", ["G2","C3"], [ [[0,1],[0,0,0]], [[0,0],[2,0,0]], [[1,0],[0,1,0]] ], [ [[1,0],[1,0,0]], [[0,0],[0,0,1]] ], [2,3,5,7,11,13,17,19]>,
    <"A1.G2", ["A1","G2"], [ [[2],[0,0]], [[0],[0,1]], [[4],[1,0]], [[2],[2,0]] ], [ [[3],[1,0]], [[1],[0,1]] ], [3,5,7,11,13,17,19]>,
    <"A2",    ["A2"],      [ [[1,1]], [[4,4]] ], [ [[6,0]], [[0,6]] ], [5,7,11,13,17,19]>,
    <"A1.A1", ["A1","A1"], [], [ [[6],[3]], [[4],[1]], [[2],[5]] ], [5,7,11,13,17,19]>
*];

for ic in which do
    cs := cases[ic];
    QXs := [ OwnQ[t] : t in cs[2] ];
    PQ, facs := NFProductQ(QXs);
    vW := &cat[ NFProductWeights(QXs, hw) : hw in cs[4] ];
    assert #vW eq 56;
    t0 := Cputime();
    if #cs[3] gt 0 then
        aW := &cat[ NFProductWeights(QXs, hw) : hw in cs[3] ];
        assert #aW eq 133;
        embs, nraw := NFTorusSearchW(Q, PQ, aW, vW, order);
    else
        embs := NFTorusSearchV(Q, PQ, vW);
        nraw := #embs;
        // the torus must be regular
        embs := [ e : e in embs | forall{ v : v in Q`roots | exists{ s : s in [1..2] | &+[ v[i]*e[1][i][s] : i in [1..7] ] ne 0 } } ];
    end if;
    printf "%o < E7: %o torus embeddings (%o before the checks), %o s\n", cs[1], #embs, nraw, Cputime(t0);
    if #embs eq 0 then continue; end if;
    printf "  first embedding r = %o\n", embs[1][1];
    NFRunIntegral(Q, UQ, PQ, facs, embs[1], "E7", cs[1], cs[5], OwnUQ, OwnForm);
end for;
quit;