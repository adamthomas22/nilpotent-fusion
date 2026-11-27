// maximal-a1.m : the maximal subgroups of type A1 of the exceptional groups
// (Liebeck-Seitz):
//   1 G2, p >= 7      2 F4, p >= 13     3 E7, p >= 17     4 E7, p >= 19
//   5 E8, p >= 23     6 E8, p >= 29     7 E8, p >= 31
// Characteristic 0: e is Stewart's representative of a distinguished orbit
// (regular, E7(a1), E8(a2) or E8(a1)), h the element of Lie(T) with
// beta(h) = 2 on the roots of e, and f the solution of [e, f] = h in the
// weight space -2 of h.  The subgroup is the A1 with Lie algebra <e, h, f>.
// Printed: the labelled diagram of h, the restriction of Lie(G) and of V_min,
// and the primes at which e or f is not primitive or a divided power of e or
// f (on Lie(G) or V_min) is not integral.
// Characteristic p: the reduction, through NFRunIntegralMaps as for the other
// subgroups.  Cases from NF_CASES, primes from NF_PRIMES (primes below the
// least prime of a case are skipped).  Rows: ROW (nilpotent), UROW (unipotent).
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

which := [ StringToInteger(x) : x in Split(GetEnv("NF_CASES"), ",") ];
primes := [ StringToInteger(x) : x in Split(GetEnv("NF_PRIMES"), ",") ];
OwnQ := AssociativeArray(); OwnUQ := AssociativeArray(); OwnForm := AssociativeArray();
OwnQ["A1"] := NFQSetup("A1"); OwnUQ["A1"] := NFUQSetup(OwnQ["A1"]);

// <G, orbit of e, least prime, name of the subgroup in the rows,
//  highest weights of the composition factors of V_min and of Lie(G)>
// The highest weights are those of Thomas, The irreducible subgroups of
// exceptional algebraic groups, arXiv:1608.05103, Chapter 12, Tables 1, 2, 4, 5
// (subgroups G2(#3), F4(#10), E7(#20), E7(#21), E8(#40), E8(#41), E8(#42)).
cases := [*
    <"G2", "G2",     7,  "A1",        [6],           [10,2]>,
    <"F4", "F4",     13, "A1",        [16,8],        [22,14,10,2]>,
    <"E7", "E7(a1)", 17, "A1[p>=17]", [21,15,11,5],  [26,22,18,16,14,10,10,6,2]>,
    <"E7", "E7",     19, "A1[p>=19]", [27,17,9],     [34,26,22,18,14,10,2]>,
    <"E8", "E8(a2)", 23, "A1[p>=23]", [],            [38,34,28,26,22,22,18,16,14,10,6,2]>,
    <"E8", "E8(a1)", 29, "A1[p>=29]", [],            [46,38,34,28,26,22,18,14,10,2]>,
    <"E8", "E8",     31, "A1[p>=31]", [],            [58,46,38,34,26,22,14,2]>
*];

// a multiset of sl2-weights as a sum of characters of Weyl modules W(n):
// the highest weights n, decreasing, with multiplicity
function A1HighestWeights(ws)
    mult := func< k | #[ w : w in ws | w eq k ] >;
    out := [];
    for k in [Maximum(ws)..0 by -1] do
        c := mult(k) - mult(k+2);
        assert c ge 0 and mult(k) eq mult(-k);
        out cat:= [ k : i in [1..c] ];
    end for;
    return out;
end function;

function A1Decomposition(ws)
    hw := A1HighestWeights(ws);
    s := "";
    for k in Reverse(Sort(SetToSequence(Set(hw)))) do
        c := #[ x : x in hw | x eq k ];
        s cat:= (s eq "" select "" else " + ") cat "W(" cat IntegerToString(k) cat ")";
        if c gt 1 then s cat:= "^" cat IntegerToString(c); end if;
    end for;
    return s;
end function;

// the primes dividing a denominator of some M^k/k!, and the largest k with M^k ne 0
function A1BadPrimes(M)
    P := M^0; k := 0; den := 1;
    while true do
        P := P*M/(k+1);
        if P eq 0 then break; end if;
        k +:= 1;
        den := LCM(den, LCM([ Denominator(c) : c in Eltseq(P) ]));
    end while;
    return PrimeDivisors(den), k;
end function;

for ic in which do
    cs := cases[ic]; gname := cs[1]; orbit := cs[2]; p0 := cs[3]; name := cs[4];
    t0 := Cputime();
    Q := NFQSetup(gname); UQ := NFUQSetup(Q);
    S0 := NFPSetup(Q, 0 : Field := QQ); L := S0`L;
    N := #Q`pos; n := Q`n; rk := Q`rank;
    C := ChangeRing(Matrix(Q`cartan), QQ);                 // C[i][j] = <alpha_i, alpha_j^vee>
    rr := [ r : r in NFReps[gname] | r[1] eq orbit ];
    assert #rr eq 1 and rr[1][3] eq 0;
    e := NFSum(S0, rr[1][2]);
    B := Matrix(QQ, [ [ StringToInteger(a[i]) : i in [1..#a] ] : a in rr[1][2] ]);
    assert Nrows(B) eq rk and Rank(B) eq rk;
    // h = sum lam_i h_i with beta(h) = 2 for every root beta of e
    lamv := Solution(Transpose(B*C), Vector(QQ, [ 2 : i in [1..rk] ]));
    assert forall{ i : i in [1..rk] | Denominator(lamv[i]) eq 1 };
    lam := [ ZZ!lamv[i] : i in [1..rk] ];
    h := &+[ lam[i]*L.(2*N+i) : i in [1..rk] ];
    assert h*e eq 2*e;
    wt := [ ZZ!(&+[ Q`roots[j][k]*C[k][i]*lam[i] : k in [1..rk], i in [1..rk] ]) : j in [1..2*N] ];
    assert forall{ j : j in [1..2*N] | h*L.j eq wt[j]*L.j };
    // f in the weight space -2
    i2 := [ j : j in [1..2*N] | wt[j] eq -2 ];
    A := Matrix(QQ, [ Eltseq(e*L.j) : j in i2 ]);
    ok, x, K := IsConsistent(A, Vector(QQ, Eltseq(h)));
    assert ok and Dimension(K) eq 0;                       // f exists and is unique
    f := &+[ x[i]*L.i2[i] : i in [1..#i2] ];
    assert e*f eq h and h*f eq -2*f;
    // e is distinguished: dim g(0) = dim g(2), and the centraliser has dimension dim g(0)
    d0 := rk + #[ j : j in [1..2*N] | wt[j] eq 0 ];
    d2 := #[ j : j in [1..2*N] | wt[j] eq 2 ];
    dc := Dimension(Kernel(NFAd(S0, e)));
    // labelled diagram: the dominant conjugate of h
    mu := lam;
    while exists(i){ i : i in [1..rk] | &+[ C[i][j]*mu[j] : j in [1..rk] ] lt 0 } do
        mu[i] -:= ZZ!(&+[ C[i][j]*mu[j] : j in [1..rk] ]);
    end while;
    diagram := [ ZZ!(&+[ C[i][j]*mu[j] : j in [1..rk] ]) : i in [1..rk] ];
    printf "%o < %o (%o): e = Stewart's representative of %o, h = %o in the simple coroots; labelled diagram %o; dim g(0) = %o, dim g(2) = %o, dim C(e) = %o\n",
        name, gname, orbit, orbit, lam, &cat[ IntegerToString(c) : c in diagram ], d0, d2, dc;
    assert d0 eq d2 and dc eq d0;
    adw := wt cat [ 0 : i in [1..rk] ];
    // W(n) with n < 2p - 2 has composition factors L(n) and, for n >= p, L(2p - 2 - n)
    printf "%o < %o: Lie(G) restricts as %o; largest weight %o; no trivial composition factor for p >= %o (no W(0), largest weight less than 2p - 2): %o; equal to the table of Thomas: %o\n",
        name, gname, A1Decomposition(adw), Maximum(adw), p0, Maximum(adw) lt 2*p0 - 2 and 0 notin A1HighestWeights(adw), A1HighestWeights(adw) eq cs[6];
    assert A1HighestWeights(adw) eq cs[6];
    assert Maximum(adw) lt 2*p0 - 2 and 0 notin A1HighestWeights(adw);
    if gname ne "E8" then
        ev := Eigenvalues(NFVMatrix(S0, h));
        vw := &cat[ [ ZZ!t[1] : i in [1..t[2]] ] : t in ev ];
        assert #vw eq S0`dimV;
        printf "%o < %o: V_min restricts as %o; equal to the table of Thomas: %o\n", name, gname, A1Decomposition(vw), A1HighestWeights(vw) eq cs[5];
        assert A1HighestWeights(vw) eq cs[5];
    end if;
    // where the lattice fails: f not integral or zero modulo the prime (e has
    // coefficients 1), or a divided power not integral
    cf := [ c : c in Eltseq(f) | c ne 0 ];
    fden := PrimeDivisors(LCM([ Denominator(c) : c in cf ]));
    fall := PrimeDivisors(GCD([ Numerator(c) : c in cf ]));
    fsome := PrimeDivisors(LCM([ Numerator(c) : c in cf ]));
    printf "%o < %o: f has %o nonzero coefficients (%o of them on the negatives of the roots of e); primes in a denominator %o, dividing every numerator %o, dividing some numerator %o\n",
        name, gname, #cf, #[ j : j in [1..N] | Eltseq(e)[j] ne 0 and Eltseq(f)[j+N] ne 0 ], fden, fall, fsome;
    bad := Set(fden) join Set(fall);
    for t in [* <"e", e>, <"f", f> *] do
        bp, k := A1BadPrimes(NFAd(S0, t[2]));
        printf "%o < %o: divided powers of ad %o: (ad %o)^%o ne 0, denominators at the primes %o\n", name, gname, t[1], t[1], k, bp;
        bad join:= Set(bp);
        if gname ne "E8" then
            bp, k := A1BadPrimes(NFVMatrix(S0, t[2]));
            printf "%o < %o: divided powers of %o on V_min: power %o ne 0, denominators at the primes %o\n", name, gname, t[1], k, bp;
            bad join:= Set(bp);
        end if;
    end for;
    printf "%o < %o: the lattice with e, f is good at every prime outside %o; least prime of Liebeck-Seitz %o; consistent %o (%o s)\n",
        name, gname, Sort(SetToSequence(bad)), p0, forall{ q : q in bad | q lt p0 } and PreviousPrime(p0) in bad, Cputime(t0);
    ps := [ p : p in primes | p ge p0 ];
    for p in ps do
        Ref, mism := NFReference(Q, p);
        printf "%o p=%o: reference with %o orbits, mismatches with Stewart's table %o\n", gname, p, #Ref`labels, mism;
    end for;
    PQ, facs := NFProductQ([ OwnQ["A1"] ]);
    m := AssociativeArray();
    m[[1]] := < e, f >;
    NFRunIntegralMaps(Q, UQ, PQ, facs, QQ, S0, [* m *], [ lam ], gname, name, ps, OwnUQ, OwnForm);
end for;
quit;
