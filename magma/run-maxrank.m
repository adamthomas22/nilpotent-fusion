// run-maxrank.m : fusion for the maximal-rank reductive maximal connected
// subgroups of G2 and F4.
load "core.m";
load "data.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";

// name of X, condition on p, list of factors <display name, type, base in G>
NFMaxRank := AssociativeArray();
NFMaxRank["G2"] := [*
    <"A1.tA1", func< p | true >, [* <"A1","A1",["32"]>, <"tA1","A1",["10"]> *]>,
    <"A2",     func< p | true >, [* <"A2","A2",["01","31"]> *]>,
    <"tA2",    func< p | p eq 3 >, [* <"tA2","A2",["10","11"]> *]>
*];
NFMaxRank["F4"] := [*
    <"B4",     func< p | true >, [* <"B4","B4",["0122","1000","0100","0010"]> *]>,
    <"C4",     func< p | p eq 2 >, [* <"C4","C4",["1110","0001","0010","0100"]> *]>,
    <"A1.C3",  func< p | p ne 2 >, [* <"A1","A1",["2342"]>, <"C3","C3",["0001","0010","0100"]> *]>,
    <"A2.tA2", func< p | true >, [* <"A2","A2",["1000","1342"]>, <"tA2","A2",["0010","0001"]> *]>
*];

OwnQ := AssociativeArray();
for t in ["A1","A2","B4","C4","C3"] do OwnQ[t] := NFQSetup(t); end for;
OwnForm := AssociativeArray();
for t in ["B4","C4"] do
    OwnForm[t] := < t[1], NFInvariantForm(OwnQ[t]) >;
    printf "invariant form on the natural module of %o: symmetric %o, alternating %o, determinant %o, diagonal %o\n",
        t, OwnForm[t][2] eq Transpose(OwnForm[t][2]), OwnForm[t][2] eq -Transpose(OwnForm[t][2]),
        Determinant(OwnForm[t][2]), [ OwnForm[t][2][i][i] : i in [1..Nrows(OwnForm[t][2])] ];
end for;

for name in ["G2","F4"] do
    Q := NFQSetup(name);
    primes := name eq "G2" select [2,3,5,7,11,13] else [2,3,5,7,11,13,17,19];
    for X in NFMaxRank[name] do
        for p in primes do
            if not X[2](p) then continue; end if;
            t0 := Cputime();
            Ref := NFReference(Q, p);
            S := Ref`S;
            maps := [* *]; factors := [* *];
            for f in X[3] do
                m := NFSubsystemRootMap(S, OwnQ[f[2]], f[3]);
                Append(~maps, m);
                if IsDefined(OwnForm, f[2]) then
                    Append(~factors, NFFactorClasses(S, OwnQ[f[2]], m : Form := OwnForm[f[2]]));
                else
                    Append(~factors, NFFactorClasses(S, OwnQ[f[2]], m));
                end if;
            end for;
            torus := [ S`L.(2*#Q`pos + i) : i in [1..Q`rank] ];
            ok, d := NFCheckSubalgebra(S, maps, torus);
            assert ok;
            rows := NFFusion(Ref, factors);
            printf "FUSION %o %o p=%o dimLieX=%o classes=%o time=%o\n", name, X[1], p, d,
                [ #f : f in factors ], Cputime(t0);
            for r in rows do
                printf "ROW %o %o p=%o | %o | %o\n", name, X[1], p, r[1], r[2];
            end for;
        end for;
    end for;
end for;
quit;
