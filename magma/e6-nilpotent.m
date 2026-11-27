// e6-nilpotent.m : nilpotent fusion for the reductive maximal connected
// subgroups of E6:  A1A5, A2A2A2 (maximal rank), F4, C4 (p ne 2), A2G2,
// G2 (p ne 7), A2 (p >= 5).
load "core.m";
load "data.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";
load "fold.m";
load "torus.m";
load "chevalley.m";

Q := NFQSetup("E6");
OwnQ := AssociativeArray();
for t in ["A1","A2","A5","C4","F4","G2"] do OwnQ[t] := NFQSetup(t); end for;
primes := [2,3,5,7,11,13];
unit := func< i | [ (j eq i) select 1 else 0 : j in [1..6] ] >;
all6 := [ unit(i) : i in [1..6] ];

// graph automorphism 1<->6, 3<->5; restricted roots in F4 coordinates (alpha2, alpha4, alpha3+alpha5, alpha1+alpha6)
foldF4 := NFFold(Q, all6, [6,2,5,4,3,1], [1,1,1,1,1,1], [ [2], [4], [3,5], [1,6] ]);
// the same twisted by the involution t of T with alpha2(t) = -1: fixed points C4
foldC4 := NFFold(Q, all6, [6,2,5,4,3,1], [1,-1,1,1,1,1], [ [2], [4], [3,5], [1,6] ]);
// triality on the D4 Levi subalgebra (centre alpha4): restricted roots (short, long) of G2
foldG2 := NFFold(Q, [ unit(4), unit(2), unit(3), unit(5) ], [1,3,4,2], [1,1,1,1], [ [2,3,4], [1] ]);
printf "folds: F4 %o root elements, C4 %o, G2 %o\n", #Keys(foldF4), #Keys(foldC4), #Keys(foldG2);
assert #Keys(foldF4) eq 48 and #Keys(foldC4) eq 32 and #Keys(foldG2) eq 12;

order := [4,2,3,5,1,6];
tG2, nG2 := NFTorusSearch(Q, OwnQ["G2"], [ [0,1], [1,1] ], [ [2,0] ], order);
printf "G2 < E6: %o torus embeddings with dominant 2rho^vee (%o before the V27 and lattice checks)\n", #tG2, nG2;
for t in tG2 do printf "  r = %o, cocharacters %o\n", t[1], t[2]; end for;
tA2, nA2 := NFTorusSearch(Q, OwnQ["A2"], [ [1,1], [4,1], [1,4] ], [ [2,2] ], order);
printf "A2 < E6: %o torus embeddings with dominant 2rho^vee (%o before the V27 and lattice checks)\n", #tA2, nA2;
for t in tA2 do printf "  r = %o, cocharacters %o\n", t[1], t[2]; end for;

procedure PrintRows(name, p, rows)
    for r in rows do printf "ROW E6 %o p=%o | %o | %o\n", name, p, r[1], r[2]; end for;
end procedure;

torusOf := func< m, QX | [ m[[ (i eq j) select 1 else 0 : i in [1..QX`rank] ]][1]*m[[ (i eq j) select 1 else 0 : i in [1..QX`rank] ]][2] : j in [1..QX`rank] ] >;

for p in primes do
    t0 := Cputime();
    Ref := NFReference(Q, p); S := Ref`S; L := S`L; F := S`F;
    T6 := [ L.(72+i) : i in [1..6] ];

    // ---- maximal rank -----------------------------------------------------
    for X in [* <"A1.A5", [* <"A1", ["122321"]>, <"A5", ["100000","001000","000100","000010","000001"]> *]>,
               <"A2.A2.A2", [* <"A2", ["100000","001000"]>, <"A2", ["000010","000001"]>, <"A2", ["010000","112321"]> *]> *] do
        maps := [* NFSubsystemRootMap(S, OwnQ[f[1]], f[2]) : f in X[2] *];
        ok, d := NFCheckSubalgebra(S, maps, T6); assert ok;
        factors := [* NFTypeAClasses(S, OwnQ[X[2][i][1]], maps[i]) : i in [1..#maps] *];
        printf "FUSION E6 %o p=%o dimLieX=%o\n", X[1], p, d;
        PrintRows(X[1], p, NFFusion(Ref, factors));
    end for;

    // ---- F4 ------------------------------------------------------------------
    m := NFFoldRootMap(S, OwnQ["F4"], foldF4, [ [1,0,0,0], [0,1,0,0], [0,0,1,0], [0,0,0,1] ]);
    ok, d := NFCheckSubalgebra(S, [* m *], torusOf(m, OwnQ["F4"])); assert ok and d eq 52;
    printf "FUSION E6 F4 p=%o dimLieX=%o\n", p, d;
    PrintRows("F4", p, NFFusion(Ref, [* NFExceptionalClasses(S, OwnQ["F4"], m) *]));

    // ---- C4, p odd -------------------------------------------------------------
    if p ne 2 then
        m := NFFoldRootMap(S, OwnQ["C4"], foldC4, [ [1,1,1,0], [0,0,0,1], [0,0,1,0], [0,1,0,0] ]);
        ok, d := NFCheckSubalgebra(S, [* m *], torusOf(m, OwnQ["C4"])); assert ok and d eq 36;
        cls := NFFactorClasses(S, OwnQ["C4"], m : MaxG := 3);
        printf "FUSION E6 C4 p=%o dimLieX=%o classes=%o\n", p, d, #cls;
        PrintRows("C4", p, NFFusion(Ref, [* cls *]));
    end if;

    // ---- A2G2 ------------------------------------------------------------------
    m := NFFoldRootMap(S, OwnQ["G2"], foldG2, [ [1,0], [0,1] ]);
    hG := torusOf(m, OwnQ["G2"]);
    ok, d := NFCheckSubalgebra(S, [* m *], hG); assert ok and d eq 14;
    V := VectorSpace(F, Q`n);
    K := V;
    for y in hG cat &cat[ [ m[g][1], m[g][2] ] : g in OwnQ["G2"]`pos ] do
        K := K meet Kernel(NFAdMatrix(L, y));
    end for;
    cdim := func< x | Dimension(K meet Kernel(NFAdMatrix(L, x))) >;
    printf "A2G2 p=%o: dim of the centraliser of Lie(G2) = %o\n", p, Dimension(K);
    reg := []; sub := [];
    if p le 3 then
        byc := AssociativeArray();
        for v in K do
            if v eq 0 then continue; end if;
            x := L!Eltseq(v);
            if not NFIsNilpotent(S, x) then continue; end if;
            c := cdim(x);
            if not IsDefined(byc, c) then byc[c] := [ x ]; else Append(~byc[c], x); end if;
        end for;
        ks := Sort(SetToSequence(Keys(byc)));
        for c in ks do
            printf "A2G2 p=%o: %o nilpotent elements with centraliser of dimension %o in the centraliser, G-classes %o\n",
                p, #byc[c], c, { NFRecognise(Ref, x) : x in byc[c][1..Minimum(#byc[c], 40)] };
        end for;
        assert #ks eq 2;
        reg := byc[ks[1]]; sub := byc[ks[2]];
    else
        assert Dimension(K) eq 8;
        while #reg lt 4 do
            x := L!Eltseq(Random(K));
            if x ne 0 and NFIsNilpotent(S, x) and cdim(x) eq 2 then Append(~reg, x); end if;
        end while;
        for x in reg do
            repeat
                z := L!Eltseq(Random(K));
                y := x*(x*(x*(x*z)));
            until y ne 0;
            assert V!Eltseq(y) in K and NFIsNilpotent(S, y) and cdim(y) eq 4;
            Append(~sub, y);
        end for;
        printf "A2G2 p=%o: G-classes of sampled regular nilpotents %o, of [2,1] nilpotents %o\n", p,
            { NFRecognise(Ref, x) : x in reg }, { NFRecognise(Ref, x) : x in sub };
    end if;
    clsA := [* <"[2,1]", 0, [ sub[1] ], []>, <"[3]", 0, [ reg[1] ], []> *];
    printf "FUSION E6 A2.G2 p=%o dimLieX=%o\n", p, Dimension(K) + 14;
    PrintRows("A2.G2", p, NFFusion(Ref, [* clsA, NFExceptionalClasses(S, OwnQ["G2"], m) *]));

    // ---- G2 (p ne 7) and A2 (p >= 5): root elements in the weight spaces ----
    // Over the field of p^2 elements, where both solutions are rational.
    Ref2 := NFReference(Q, p : Degree := 2); S2 := Ref2`S;
    for X in [* <"G2", tG2, p ne 7>, <"A2", tA2, p ge 5> *] do
        if not X[3] then continue; end if;
        QX := OwnQ[X[1]];
        first := [* *]; nsol := 0; agree := true;
        for itor in [1..#X[2]] do
            maps, hX, report := NFChevalleySolve(S2, QX, X[2][itor]);
            if itor eq 1 then printf "%o < E6 p=%o, torus 1: %o\n", X[1], p, report; end if;
            for isol in [1..#maps] do
                m := maps[isol];
                ok, d := NFCheckSubalgebra(S2, [* m *], hX);
                assert ok and d eq QX`n;
                if X[1] eq "G2" then cls := NFExceptionalClasses(S2, QX, m);
                else cls := NFTypeAClasses(S2, QX, m); end if;
                rows := NFFusion(Ref2, [* cls *]);
                nsol +:= 1;
                if nsol eq 1 then
                    first := rows;
                    Mod := RModule([ NFVMatrix(S2, m[g][i]) : i in [1,2], g in QX`pos ]);
                    printf "%o < E6 p=%o: Lie(X) of dimension %o, V27 irreducible over F_{p^2}: %o\n", X[1], p, d, IsIrreducible(Mod);
                else
                    if [ <x[1], x[2]> : x in rows ] ne [ <x[1], x[2]> : x in first ] then agree := false; end if;
                end if;
            end for;
        end for;
        printf "%o < E6 p=%o: %o solutions over %o torus embeddings, all with the same fusion: %o\n", X[1], p, nsol, #X[2], agree;
        if nsol gt 0 then
            printf "FUSION E6 %o p=%o\n", X[1], p;
            PrintRows(X[1], p, first);
        end if;
    end for;
    printf "E6 p=%o done in %o s\n", p, Cputime(t0);
end for;
quit;
