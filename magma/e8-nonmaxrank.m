// e8-nonmaxrank.m : the reductive maximal connected subgroups of E8 that are
// not of maximal rank (maximal A1 excluded):
//   1 G2F4            torus search, Chevalley relations in characteristic 0, integral models
//   2 B2 (p >= 5)     the same
//   3 A1A2 (p >= 5)   T_X is not regular.  A2 < A7 (Levi) through the adjoint
//                     module of sl3, A1 = the centraliser of A2; then integral models
//   4 F4 (p = 3)      no lift to characteristic 0: torus search and Chevalley
//                     relations directly in characteristic 3
// Cases from NF_CASES, primes from NF_PRIMES.  Rows: ROW (nilpotent), UROW (unipotent).
load "core.m";
load "data.m";
load "data-e8.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";
load "torus.m";
load "chevalley.m";
load "unipotent.m";
load "ufactor.m";
load "product.m";
load "integral.m";
load "nonregular.m";

which := [ StringToInteger(x) : x in Split(GetEnv("NF_CASES"), ",") ];
primes := [ StringToInteger(x) : x in Split(GetEnv("NF_PRIMES"), ",") ];
Q := NFQSetup("E8"); UQ := NFUQSetup(Q);
OwnQ := AssociativeArray(); OwnUQ := AssociativeArray(); OwnForm := AssociativeArray();
for t in ["A1","A2","B2","G2","F4"] do OwnQ[t] := NFQSetup(t); OwnUQ[t] := NFUQSetup(OwnQ[t]); end for;
OwnForm["B2"] := NFInvariantForm(OwnQ["B2"]);
order := [4,2,3,5,1,6,7,8];
N := #Q`pos; n := Q`n;

// ---- 1, 2: regular torus ---------------------------------------------------
// <name, types, highest weights of Lie(G)|X, least prime>
cases := [*
    <"G2.F4", ["G2","F4"], [ [[0,1],[0,0,0,0]], [[0,0],[1,0,0,0]], [[1,0],[0,0,0,1]] ], 2>,
    <"B2",    ["B2"],      [ [[0,2]], [[3,2]], [[0,6]] ], 5>
*];
for ic in [ i : i in which | i le 2 ] do
    cs := cases[ic];
    QXs := [ OwnQ[t] : t in cs[2] ];
    PQ, facs := NFProductQ(QXs);
    aW := &cat[ NFProductWeights(QXs, hw) : hw in cs[3] ];
    assert #aW eq 248;
    t0 := Cputime();
    embs, nraw := NFTorusSearchW(Q, PQ, aW, aW, order : Regular := cs[1] ne "B2");
    printf "%o < E8: %o torus embeddings (%o before the checks), %o s\n", cs[1], #embs, nraw, Cputime(t0);
    if #embs eq 0 then continue; end if;
    printf "  first embedding r = %o\n", embs[1][1];
    if cs[1] eq "B2" then
        // T_X is not regular: dim C(T_X) = 12
        S0 := NFPSetup(Q, 0 : Field := QQ);
        t0 := Cputime();
        maps, hX, report := NFSolveRank2NR(S0, OwnQ["B2"], embs[1]);
        printf "B2 < E8 in characteristic 0 (%o s): %o\n", Cputime(t0), report;
        if #maps eq 0 then continue; end if;
        NFRunIntegralMaps(Q, UQ, PQ, facs, QQ, S0, maps, embs[1][2], "E8", "B2", [ p : p in primes | p ge 5 ], OwnUQ, OwnForm);
    else
        NFRunIntegral(Q, UQ, PQ, facs, embs[1], "E8", cs[1], [ p : p in primes | p ge cs[4] ], OwnUQ, OwnForm);
    end if;
end for;

// ---- 3: A1A2 ---------------------------------------------------------------
if 3 in which then
    t0 := Cputime();
    S0 := NFPSetup(Q, 0 : Field := QQ); L := S0`L;
    beta := ["10000000","00100000","00010000","00001000","00000100","00000010","00000001"];
    E := [ [ L!0 : j in [1..8] ] : i in [1..8] ];           // images of the matrix units of sl8
    for i in [1..7] do
        v := [ StringToInteger(beta[i][k]) : k in [1..8] ];
        E[i][i+1] := NFRoot(S0, v);
        E[i+1][i] := NFRoot(S0, [ -c : c in v ]);
    end for;
    for d in [2..7] do for i in [1..8-d] do
        j := i + d;
        E[i][j] := E[i][j-1]*E[j-1][j];
        E[j][i] := E[j][j-1]*E[j-1][i];
    end for; end for;
    H := [ E[i][i+1]*E[i+1][i] : i in [1..7] ];              // images of E_ii - E_(i+1)(i+1)
    phi := function(A)
        x := L!0;
        for i in [1..8] do for j in [1..8] do
            if i ne j and A[i][j] ne 0 then x +:= A[i][j]*E[i][j]; end if;
        end for; end for;
        s := 0;
        for i in [1..7] do s +:= A[i][i]; x +:= s*H[i]; end for;
        return x;
    end function;
    // adjoint module of sl3 in its Chevalley basis: M[i] = matrix of ad b_i on columns
    QA := OwnQ["A2"];
    M := [ ZeroMatrix(QQ, 8, 8) : i in [1..8] ];
    for t in QA`SC do M[t[1]][t[3]][t[2]] := t[4]; end for;
    for i in [1..8] do for j in [1..8] do
        assert phi(M[i]*M[j] - M[j]*M[i]) eq phi(M[i])*phi(M[j]);
    end for; end for;
    img := [ phi(X) : X in M ];
    // A1 = centraliser of the image of sl3
    Abig := HorizontalJoin([ NFAd(S0, img[i]) : i in [1,2,4,5] ]);
    C := Kernel(Abig);
    printf "A1.A2 < E8: the centraliser of A2 (in A7 by its adjoint module) in Lie(E8) has dimension %o\n", Dimension(C);
    assert Dimension(C) eq 3;
    Cb := Basis(C);
    K0 := Kernel(Matrix(QQ, [ [ b[j] : j in [1..2*N] ] : b in Cb ]));
    assert Dimension(K0) eq 1;
    k0 := Basis(K0)[1];
    h0 := L!Eltseq(&+[ k0[i]*Cb[i] : i in [1..3] ]);
    ev := [ Eltseq(h0*L.j)[j] : j in [1..2*N] ];              // [h0, e_v] = v(h0) e_v
    e := L!0; f := L!0;
    for b in Cb do
        c := Eltseq(b);
        ep := L![ (j le 2*N and ev[j] gt 0) select c[j] else 0 : j in [1..n] ];
        fp := L![ (j le 2*N and ev[j] lt 0) select c[j] else 0 : j in [1..n] ];
        if ep ne 0 then e := ep; end if;
        if fp ne 0 then f := fp; end if;
    end for;
    assert e ne 0 and f ne 0;
    lams := { ev[j] : j in [1..2*N] | Eltseq(e)[j] ne 0 };
    assert #lams eq 1;
    h := (2/Rep(lams))*h0;
    assert h*e eq 2*e and h*f eq -2*f;
    mu := [ Eltseq(e*f)[j]/Eltseq(h)[j] : j in [2*N+1..n] | Eltseq(h)[j] ne 0 ][1];
    f := f/mu;
    assert e*f eq h;
    PQ, facs := NFProductQ([ OwnQ["A1"], OwnQ["A2"] ]);
    m := AssociativeArray();
    m[[1,0,0]] := < e, f >;
    m[[0,1,0]] := < img[1], img[4] >;
    m[[0,0,1]] := < img[2], img[5] >;
    m[[0,1,1]] := < img[3], img[6] >;
    hs := [ h, img[7], img[8] ];
    lam := [];
    for x in hs do
        c := Eltseq(x);
        assert forall{ j : j in [1..2*N] | c[j] eq 0 } and forall{ j : j in [2*N+1..n] | Denominator(c[j]) eq 1 };
        Append(~lam, [ ZZ!c[2*N+i] : i in [1..8] ]);
    end for;
    // the character of Lie(E8) on T_X
    got := [ [ &+[ v[k]*Q`cartan[k][i]*lam[s][i] : k in [1..8], i in [1..8] ] : s in [1..3] ] : v in Q`roots ] cat [ [0,0,0] : i in [1..8] ];
    QXs := [ OwnQ["A1"], OwnQ["A2"] ];
    want := &cat[ NFProductWeights(QXs, hw) : hw in [ [[6],[1,1]], [[2],[2,2]], [[4],[3,0]], [[4],[0,3]], [[2],[0,0]], [[0],[1,1]] ] ];
    assert #want eq 248 and Sort(got) eq Sort(want);
    printf "A1.A2 < E8: Chevalley basis over Q found, T_X in T with cocharacters %o; Lie(E8) restricts as (6,11)+(2,22)+(4,30)+(4,03)+(2,00)+(0,11); dim C(T_X) = %o (%o s)\n",
        lam, #[ w : w in got | w eq [0,0,0] ], Cputime(t0);
    NFRunIntegralMaps(Q, UQ, PQ, facs, QQ, S0, [* m *], lam, "E8", "A1.A2", [ p : p in primes | p ge 5 ], OwnUQ, OwnForm);
end if;

// ---- 4: F4, p = 3 ----------------------------------------------------------
if 4 in which then
    p := 3; QX := OwnQ["F4"];
    // weights of L(1000) + L(0010) in characteristic 3: W(0010) - W(0001) + W(0000)
    wts := NFWeylWeights(QX, [0,0,1,0]);
    for w in NFWeylWeights(QX, [0,0,0,1]) do
        i := Index(wts, w); assert i gt 0; Remove(~wts, i);
    end for;
    Append(~wts, [0,0,0,0]);
    assert #wts eq 248;
    t0 := Cputime();
    embs, nraw := NFTorusSearchW(Q, QX, wts, wts, order);
    printf "F4 < E8 (p = 3): %o torus embeddings (%o before the checks), %o s\n", #embs, nraw, Cputime(t0);
    done := false;
    for Degree in [1,2] do
        if done then break; end if;
        Ref := NFReference(Q, p : Degree := Degree); S := Ref`S; L := S`L; F := S`F;
        t0 := Cputime();
        maps, hX, report := NFChevalleySolve(S, QX, embs[1]);
        printf "F4 < E8 over the field of %o elements (%o s): %o\n", #F, Cputime(t0), report;
        if #maps eq 0 then continue; end if;
        done := true;
        URef := NFUReference(Q, UQ, p : Degree := Degree, Perms := 1); U := URef`U;
        V := VectorSpace(F, n);
        allrows := [* *]; allurows := [* *];
        for im in [1..#maps] do
            m := maps[im];
            ok, d := NFCheckSubalgebra(S, [* m *], hX);
            assert ok and d eq 52;
            cls := NFExceptionalClasses(S, QX, m);
            rows := [ <r[1], r[2]> : r in NFFusion(Ref, [* cls *]) ];
            // root groups: x_g(1) = product of x_r(c_r) over the roots r of E8 in the weight space of g
            VX := sub< V | [ V!Eltseq(x) : x in hX ] cat &cat[ [ V!Eltseq(m[g][1]), V!Eltseq(m[g][2]) ] : g in QX`pos ] >;
            assert Dimension(VX) eq 52;
            gel := AssociativeArray();
            for g in QX`pos do
                c := Eltseq(m[g][1]);
                js := [ j : j in [1..2*N] | c[j] ne 0 ];
                assert forall{ j : j in [2*N+1..n] | c[j] eq 0 };
                fac := [];
                for j in js do
                    D := NFDividedPowers(Q`VQ[j]);
                    Append(~fac, &+[ c[j]^(k-1)*ChangeRing(D[k], F) : k in [1..#D] ]);
                end for;
                u := &*fac;
                assert u eq &*Reverse(fac);                                  // the factors commute
                assert forall{ b : b in Basis(VX) | b*u in VX };             // u normalises Lie(X)
                gel[g] := < u, u >;
            end for;
            ucls := UExceptional(U, QX, OwnUQ["F4"], p, gel);
            urows := [];
            for c in ucls do Append(~urows, <[ c[1] ], NFURecognise(URef, c[2])>); end for;
            Append(~allrows, rows); Append(~allurows, urows);
        end for;
        same := forall{ i : i in [2..#maps] | allrows[i] eq allrows[1] };
        usame := forall{ i : i in [2..#maps] | allurows[i] eq allurows[1] };
        printf "F4 < E8 p=3: %o solutions; all give the same nilpotent fusion %o, the same unipotent fusion %o\n", #maps, same, usame;
        for i in [1..#maps] do
            if i gt 1 and allrows[i] eq allrows[1] and allurows[i] eq allurows[1] then continue; end if;
            nm := i eq 1 select "F4" else "F4/solution" cat IntegerToString(i);
            for r in allrows[i] do printf "ROW E8 %o p=3 | %o | %o\n", nm, r[1], r[2]; end for;
            for r in allurows[i] do printf "UROW E8 %o p=3 | %o | %o\n", nm, r[1], r[2]; end for;
        end for;
    end for;
end if;
quit;
