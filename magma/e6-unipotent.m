// e6-unipotent.m : unipotent fusion for the subgroups of E6, by the same
// method, for comparison with e6-nilpotent.m.
//   maximal rank, F4, C4 (p odd): every prime;
//   A2G2: p >= 5 (for p = 2, 3 only the classes of the G2 factor);
//   G2 and A2: p >= 7, where the root groups of X act as truncated
//   exponentials of the root elements (every weight string has length < p).
load "core.m";
load "data.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";
load "fold.m";
load "torus.m";
load "chevalley.m";
load "unipotent.m";

Q := NFQSetup("E6"); UQ := NFUQSetup(Q);
OwnQ := AssociativeArray(); OwnUQ := AssociativeArray();
for t in ["A1","A2","A5","C4","F4","G2"] do OwnQ[t] := NFQSetup(t); OwnUQ[t] := NFUQSetup(OwnQ[t]); end for;
primes := [2,3,5,7,11,13];
unit := func< i | [ (j eq i) select 1 else 0 : j in [1..6] ] >;
all6 := [ unit(i) : i in [1..6] ];
foldF4 := NFFold(Q, all6, [6,2,5,4,3,1], [1,1,1,1,1,1], [ [2], [4], [3,5], [1,6] ]);
foldC4 := NFFold(Q, all6, [6,2,5,4,3,1], [1,-1,1,1,1,1], [ [2], [4], [3,5], [1,6] ]);
foldG2 := NFFold(Q, [ unit(4), unit(2), unit(3), unit(5) ], [1,3,4,2], [1,1,1,1], [ [2,3,4], [1] ]);
order := [4,2,3,5,1,6];
tG2 := NFTorusSearch(Q, OwnQ["G2"], [ [0,1], [1,1] ], [ [2,0] ], order);
tA2 := NFTorusSearch(Q, OwnQ["A2"], [ [1,1], [4,1], [1,4] ], [ [2,2] ], order);

load "ufactor.m";

for p in primes do
    t0 := Cputime();
    URef := NFUReference(Q, UQ, p : Perms := 4);
    U := URef`U; S := U`S; L := S`L; F := S`F;
    Ref := NFReference(Q, p);
    dV := []; dA := [];
    for i in [2..#URef`labels] do
        j := Index(Ref`labels, URef`labels[i]);
        if URef`invs[i][1] ne Ref`invs[j][1] then Append(~dV, URef`labels[i]); end if;
        if URef`invs[i][2] ne Ref`invs[j][2] then Append(~dA, URef`labels[i]); end if;
    end for;
    printf "UREF E6 p=%o: %o classes named, merged %o, order-free on the sampled orderings %o; blocks differ from nilpotent on V_min for %o, on Lie(G) for %o\n",
        p, #URef`labels, URef`merged, URef`orderfree, dV, dA;

    // maximal rank
    for X in [* <"A1.A5", [* <1, ["122321"]>, <5, ["100000","001000","000100","000010","000001"]> *]>,
               <"A2.A2.A2", [* <2, ["100000","001000"]>, <2, ["000010","000001"]>, <2, ["010000","112321"]> *]> *] do
        factors := [* *];
        for f in X[2] do
            gel := [ NFUProduct(U, [ NFRootIndex(Q, a) ]) : a in f[2] ];
            Append(~factors, UTypeA(U, f[1], gel));
        end for;
        URows(URef, X[1], p, factors);
    end for;

    // F4
    gel := AssociativeArray();
    for g in OwnQ["F4"]`pos do gel[g] := UFoldElement(U, foldF4[g]); end for;
    URows(URef, "F4", p, [* UExceptional(U, OwnQ["F4"], OwnUQ["F4"], p, gel) *]);

    // C4, p odd
    if p ne 2 then
        base := [ [1,1,1,0], [0,0,0,1], [0,0,1,0], [0,1,0,0] ];
        gel := AssociativeArray();
        for g in OwnQ["C4"]`pos do
            gel[g] := UFoldElement(U, foldC4[[ &+[ g[j]*base[j][i] : j in [1..4] ] : i in [1..4] ]]);
        end for;
        URows(URef, "C4", p, [* UBrute(URef, OwnQ["C4"], OwnUQ["C4"], p, gel, 3) *]);
    end if;

    // A2G2
    gel := AssociativeArray();
    for g in OwnQ["G2"]`pos do gel[g] := UFoldElement(U, foldG2[g]); end for;
    clsG := UExceptional(U, OwnQ["G2"], OwnUQ["G2"], p, gel);
    clsA := [* *];
    if p ge 5 then
        m := NFFoldRootMap(S, OwnQ["G2"], foldG2, [ [1,0], [0,1] ]);
        hG := [ m[[1,0]][1]*m[[1,0]][2], m[[0,1]][1]*m[[0,1]][2] ];
        V := VectorSpace(F, Q`n); K := V;
        for y in hG cat &cat[ [ m[g][1], m[g][2] ] : g in OwnQ["G2"]`pos ] do
            K := K meet Kernel(NFAdMatrix(L, y));
        end for;
        assert Dimension(K) eq 8;
        cdim := func< x | Dimension(K meet Kernel(NFAdMatrix(L, x))) >;
        repeat x := L!Eltseq(Random(K)); until x ne 0 and NFIsNilpotent(S, x) and cdim(x) eq 2;
        repeat y := x*(x*(x*(x*(L!Eltseq(Random(K)))))); until y ne 0;
        assert NFIsNilpotent(S, y) and cdim(y) eq 4;
        expo := function(M)
            assert M^p eq 0;
            E := M^0; P := M^0;
            for k in [1..p-1] do P := P*M/(F!k); E +:= P; end for;
            return E;
        end function;
        clsA := [* <"[2,1]", < expo(NFVMatrix(S, y)), expo(NFAdMatrix(L, y)) >>,
                   <"[3]",   < expo(NFVMatrix(S, x)), expo(NFAdMatrix(L, x)) >> *];
    elif p eq 3 then
        // root elements e1, e2 of A2 for two simple roots: root groups are
        // 1 + e + e^2/2 (every weight string of A2 on V27 and Lie(E6) has length <= 3)
        m := NFFoldRootMap(S, OwnQ["G2"], foldG2, [ [1,0], [0,1] ]);
        hG := [ m[[1,0]][1]*m[[1,0]][2], m[[0,1]][1]*m[[0,1]][2] ];
        V := VectorSpace(F, Q`n); K := V;
        for y in hG cat &cat[ [ m[g][1], m[g][2] ] : g in OwnQ["G2"]`pos ] do
            K := K meet Kernel(NFAdMatrix(L, y));
        end for;
        assert Dimension(K) eq 8;
        cdim := func< x | Dimension(K meet Kernel(NFAdMatrix(L, x))) >;
        sub := [ x : x in [ L!Eltseq(v) : v in K | v ne 0 ] | NFIsNilpotent(S, x) and cdim(x) eq 4 ];
        found := false;
        for e1 in sub do
            for e2 in sub do
                c := e1*e2;
                if c ne 0 and e1*c eq 0 and e2*c eq 0 and NFIsNilpotent(S, e1+e2) and cdim(e1+e2) eq 3 then
                    found := true; r1 := e1; r2 := e2; break;
                end if;
            end for;
            if found then break; end if;
        end for;
        assert found;
        expo := function(M)
            assert M^3 eq 0;
            return M^0 + M + M^2/(F!2);
        end function;
        u1 := < expo(NFVMatrix(S, r1)), expo(NFAdMatrix(L, r1)) >;
        u2 := < expo(NFVMatrix(S, r2)), expo(NFAdMatrix(L, r2)) >;
        clsA := [* <"[2,1]", u1>, <"[3]", mulU(u1, u2)> *];
    end if;
    URows(URef, "A2.G2", p, [* clsA, clsG *]);

    // G2 (p = 11, 13) and A2 (p = 7, 11, 13) over the field of p^2 elements
    if p ge 7 then
        URef2 := NFUReference(Q, UQ, p : Degree := 2, Perms := 1);
        U2 := URef2`U; S2 := U2`S; L2 := S2`L; F2 := S2`F;
        expo2 := function(M)
            assert M^p eq 0;
            E := M^0; P := M^0;
            for k in [1..p-1] do P := P*M/(F2!k); E +:= P; end for;
            return E;
        end function;
        ug := func< e | < expo2(NFVMatrix(S2, e)), expo2(NFAdMatrix(L2, e)) > >;
        if p ne 7 then
            maps := NFChevalleySolve(S2, OwnQ["G2"], tG2[1]);
            m := maps[1];
            xa := ug(m[[1,0]][1]); xb := ug(m[[0,1]][1]); x31 := ug(m[[3,1]][1]);
            for t in [* <"G2", mulU(xa, xb)>, <"G2(a1)", mulU(xb, x31)>, <"tA1", xa>, <"A1", xb> *] do
                printf "ROW E6 G2 p=%o | [ %o ] | %o\n", p, t[1], NFURecognise(URef2, t[2]);
            end for;
        end if;
        maps := NFChevalleySolve(S2, OwnQ["A2"], tA2[1]);
        m := maps[1];
        x1 := ug(m[[1,0]][1]); x2 := ug(m[[0,1]][1]);
        printf "ROW E6 A2 p=%o | [ [3] ] | %o\n", p, NFURecognise(URef2, mulU(x1, x2));
        printf "ROW E6 A2 p=%o | [ [2,1] ] | %o\n", p, NFURecognise(URef2, x1);
    end if;
    printf "E6 unipotent p=%o done in %o s\n", p, Cputime(t0);
end for;
quit;
