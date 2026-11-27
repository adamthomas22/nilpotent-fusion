// run-nonmaxrank.m : the reductive maximal connected subgroups of F4 that are
// not of maximal rank:  A1G2 (p ne 2)  and  G2 (p = 7).
// (The maximal A1 < G2, p >= 7, and A1 < F4, p >= 13, contain a regular
// unipotent element; their nonzero nilpotent elements are regular.)
load "core.m";
load "data.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";

Q := NFQSetup("F4");
QG2 := NFQSetup("G2");

// ------------------------------------------------------------------------
// 1.  G2 = fixed points of triality on D4 = long roots of F4.
// D4 base: centre c = 1000, outer nodes 0122, 0100, 0120.  The pinned graph
// automorphism sigma permutes the outer simple root elements cyclically.
// Root elements of G2: e_gamma for sigma-fixed roots, and
// e_gamma + sigma(e_gamma) + sigma^2(e_gamma) for orbits of length 3.
// Output: G2 root [m,n] (m short simple, n long simple) -> integer coordinates.
function NFFoldedG2(Q)
    B := Q`QB;
    c := [1,0,0,0]; o := [ [0,1,2,2], [0,1,0,0], [0,1,2,0] ];
    coords := func< x | Vector(QQ, Eltseq(x))*Q`QBinv >;
    out := AssociativeArray();
    for s in [1,-1] do
        tgt := AssociativeArray(); sgn := AssociativeArray();
        cs := [ s*x : x in c ]; os := [ [ s*x : x in v ] : v in o ];
        tgt[cs] := cs; sgn[cs] := 1;
        for i in [1..3] do tgt[os[i]] := os[(i mod 3)+1]; sgn[os[i]] := 1; end for;
        D4 := [];
        for n in [0..2] do for k1 in [0..1] do for k2 in [0..1] do for k3 in [0..1] do
            v := [ n*cs[j] + k1*os[1][j] + k2*os[2][j] + k3*os[3][j] : j in [1..4] ];
            if IsDefined(Q`idx, v) then Append(~D4, <n+k1+k2+k3, [n,k1,k2,k3], v>); end if;
        end for; end for; end for; end for;
        assert #D4 eq 12;
        Sort(~D4, func< a, b | a[1] - b[1] >);
        simple := [ cs ] cat os;
        for d in D4 do
            if d[1] eq 1 then continue; end if;
            done := false;
            for a in simple do
                dl := [ d[3][j] - a[j] : j in [1..4] ];
                if not IsDefined(tgt, dl) then continue; end if;
                x := coords(B[Q`idx[a]]*B[Q`idx[dl]]);
                N := x[Q`idx[d[3]]];
                assert N ne 0 and x eq N*coords(B[Q`idx[d[3]]]);
                // sigma(e_gamma) = (1/N) [sigma e_a, sigma e_delta]
                y := coords(B[Q`idx[tgt[a]]]*B[Q`idx[tgt[dl]]]);
                tg := [ tgt[a][j] + tgt[dl][j] : j in [1..4] ];
                M := y[Q`idx[tg]];
                assert M ne 0;
                tgt[d[3]] := tg; sgn[d[3]] := sgn[a]*sgn[dl]*M/N;
                done := true; break;
            end for;
            assert done;
        end for;
        for d in D4 do
            g1 := d[3]; g2 := tgt[g1]; g3 := tgt[g2];
            assert tgt[g3] eq g1 and sgn[g1]*sgn[g2]*sgn[g3] eq 1;
            m := s*(d[2][2]+d[2][3]+d[2][4]); n := s*d[2][1];
            v := coords(B[Q`idx[g1]]);
            if g2 eq g1 then
                assert sgn[g1] eq 1;
            else
                v +:= sgn[g1]*coords(B[Q`idx[g2]]) + sgn[g1]*sgn[g2]*coords(B[Q`idx[g3]]);
            end if;
            // the three starting points of an orbit give the same vector up to sign
            if IsDefined(out, [m,n]) then
                assert out[[m,n]] eq v or out[[m,n]] eq -v;
            else
                out[[m,n]] := v;
            end if;
        end for;
    end for;
    assert #Keys(out) eq 12;
    return out;
end function;

folded := NFFoldedG2(Q);

procedure RunA1G2(Q, QG2, folded, p)
    Ref := NFReference(Q, p); S := Ref`S; L := S`L; F := S`F;
    m := AssociativeArray();
    for g in QG2`pos do
        m[g] := < L![ F!c : c in Eltseq(folded[g]) ], L![ F!c : c in Eltseq(folded[[-g[1],-g[2]]]) ] >;
    end for;
    ha := m[[1,0]][1]*m[[1,0]][2]; hb := m[[0,1]][1]*m[[0,1]][2];
    ok, d := NFCheckSubalgebra(S, [* m *], [ ha, hb ]);
    assert ok and d eq 14;
    // centraliser of Lie(G2) in Lie(F4)
    V := VectorSpace(F, Q`n);
    K := V;
    gens := [ ha, hb ] cat &cat[ [ m[g][1], m[g][2] ] : g in QG2`pos ];
    for y in gens do K := K meet Kernel(NFAdMatrix(L, y)); end for;
    printf "A1G2 p=%o: dim centraliser of Lie(G2) = %o\n", p, Dimension(K);
    Kb := [ L!Eltseq(b) : b in Basis(K) ];
    // nilpotent elements of the centraliser
    nil := [];
    for v in K do
        if v eq 0 then continue; end if;
        x := L!Eltseq(v);
        if NFIsNilpotent(S, x) then Append(~nil, x); end if;
    end for;
    printf "A1G2 p=%o: %o nonzero nilpotent elements in the centraliser over F_p\n", p, #nil;
    labsA := { NFRecognise(Ref, x) : x in nil };
    printf "A1G2 p=%o: G-classes of nilpotent elements of the centraliser: %o\n", p, labsA;
    clsA := [* <"[2]", 0, [ nil[1] ], []> *];
    clsG := NFFactorClasses(S, QG2, m : Exceptional := true);
    rows := NFFusion(Ref, [* clsA, clsG *] : Check := true);
    printf "FUSION F4 A1.G2 p=%o dimLieX=%o\n", p, Dimension(K) + 14;
    for r in rows do printf "ROW F4 A1.G2 p=%o | %o | %o\n", p, r[1], r[2]; end for;
end procedure;

for p in [3,5,7,11,13,17,19] do RunA1G2(Q, QG2, folded, p); end for;

// ------------------------------------------------------------------------
// 2.  The maximal G2 < F4, p = 7.   V26|G2 = L(20), Lie(F4)|G2 = L(01)+L(11).
// (a) the torus: linear maps r from the F4 root lattice to the G2 root
//     lattice whose values on the short roots are the nonzero weights of L(20).
G2roots := QG2`roots;
G2norm := func< v | 2*v[1]^2 + 6*v[2]^2 - 6*v[1]*v[2] >;
G2short := [ v : v in G2roots | G2norm(v) eq 2 ];
G2long := [ v : v in G2roots | G2norm(v) eq 6 ];
tw := [ [2*v[1], 2*v[2]] : v in G2short ];
// weights of norm 14 in the root lattice: the orbit of the highest weight of L(11)
o11 := [ [a,b] : a in [-6..6], b in [-4..4] | G2norm([a,b]) eq 14 ];
assert #o11 eq 12;
wV := G2short cat G2short cat G2long cat tw;                 // nonzero weights of L(20), p = 7
wLong := G2short cat G2long cat o11;                           // images of the long roots of F4
candS := SetToSequence(Set(wV)); candL := SetToSequence(Set(wLong));
F4short := [ v : v in Q`roots | Q`norms[Q`idx[v]] eq Minimum(Q`norms) ];
F4long := [ v : v in Q`roots | Q`norms[Q`idx[v]] ne Minimum(Q`norms) ];
assert #F4short eq 24 and #F4long eq 24;
ms := func< s | Sort(s) >;
sols := [];
for r1 in candL do for r2 in candL do for r3 in candS do for r4 in candS do
    r := [ r1, r2, r3, r4 ];
    im := func< v | [ &+[ v[i]*r[i][1] : i in [1..4] ], &+[ v[i]*r[i][2] : i in [1..4] ] ] >;
    if ms([ im(v) : v in F4short ]) ne ms(wV) then continue; end if;
    if ms([ im(v) : v in F4long ]) ne ms(wLong) then continue; end if;
    Append(~sols, r);
end for; end for; end for; end for;
printf "G2max: %o torus embeddings found (one orbit of W(F4) x W(G2) has 1152 elements)\n", #sols;
// the embedding with r(alpha_i) of heights 1,0,1,1 used below
r0 := [ [1,0], [-1,1], [1,0], [1,0] ];
assert r0 in sols;

// (b) Serre generators in the weight spaces.
p := 7;
Ref := NFReference(Q, p); S := Ref`S; L := S`L; F := S`F;
im := func< v | [ &+[ v[i]*r0[i][1] : i in [1..4] ], &+[ v[i]*r0[i][2] : i in [1..4] ] ] >;
wsp := func< w | [ v : v in Q`roots | im(v) eq w ] >;
printf "G2max: roots of F4 of weight a: %o, weight b: %o\n", wsp([1,0]), wsp([0,1]);
assert wsp([1,0]) eq [ [1,0,0,0], [0,0,1,0], [0,0,0,1] ] or Set(wsp([1,0])) eq { [1,0,0,0], [0,0,1,0], [0,0,0,1] };
assert Set(wsp([0,1])) eq { [1,1,0,0], [0,1,1,0] };
// zero weight space is Lie(T): the torus of G2 is regular in F4
assert #wsp([0,0]) eq 0;
// coroots of G2 inside Lie(T):  <alpha_i, a^vee> = <r0(alpha_i), a^vee>
G2pair := func< w, i | i eq 1 select 2*w[1] - 3*w[2] else -w[1] + 2*w[2] >;   // <w, a^vee>, <w, b^vee>
C := Matrix(QQ, 4, 4, [ Q`cartan[i][j] : j in [1..4], i in [1..4] ]);          // C[i][j] = <alpha_i, alpha_j^vee>
hX := [];
for i in [1..2] do
    nvec := Vector(QQ, [ G2pair(r0[k], i) : k in [1..4] ]);
    mv := Solution(Transpose(C), nvec);           // sum_j m_j <alpha_i, alpha_j^vee> = n_i
    assert forall{ x : x in Eltseq(mv) | Denominator(x) eq 1 };
    printf "G2max: coroot %o of G2 = %o in simple coroots of F4\n", i, Eltseq(mv);
    Append(~hX, &+[ (F!ZZ!mv[j])*L.(2*#Q`pos + j) : j in [1..4] ]);
end for;
// T acts on the coordinates of e_a, e_b at 0010, 0001, 1000, 0110 through a
// basis of the character lattice, so these four coordinates may be taken to
// be 1 (each is nonzero because [e_a,f_a] = h_a and [e_b,f_b] = h_b).
P<v, U1, U2, U3, V1, V2> := PolynomialRing(F, 6);
n := Q`n;
SCp := [ t : t in Q`SC | (t[4] mod p) ne 0 ];
br := function(x, y)
    z := [ P!0 : i in [1..n] ];
    for t in SCp do
        if x[t[1]] ne 0 and y[t[2]] ne 0 then z[t[3]] +:= (F!t[4])*x[t[1]]*y[t[2]]; end if;
    end for;
    return z;
end function;
unit := function(a, coef)
    z := [ P!0 : i in [1..n] ]; z[Q`idx[a]] := coef; return z;
end function;
add := func< x, y | [ x[i] + y[i] : i in [1..n] ] >;
ea := add(add(unit([0,0,1,0], P!1), unit([0,0,0,1], P!1)), unit([1,0,0,0], P!1));
eb := add(unit([0,1,1,0], P!1), unit([1,1,0,0], v));
fa := add(add(unit([0,0,-1,0], U1), unit([0,0,0,-1], U2)), unit([-1,0,0,0], U3));
fb := add(unit([0,-1,-1,0], V1), unit([-1,-1,0,0], V2));
hvec := func< h | [ P!c : c in Eltseq(h) ] >;
eqs := [];
eqs cat:= [ x : x in add(br(ea, fa), [ -c : c in hvec(hX[1]) ]) ];
eqs cat:= [ x : x in add(br(eb, fb), [ -c : c in hvec(hX[2]) ]) ];
eqs cat:= br(ea, fb) cat br(eb, fa);
eqs cat:= br(ea, br(ea, br(ea, br(ea, eb))));
eqs cat:= br(eb, br(eb, ea));
eqs cat:= br(fa, br(fa, br(fa, br(fa, fb))));
eqs cat:= br(fb, br(fb, fa));
I := ideal< P | eqs >;
G := GroebnerBasis(I);
printf "G2max: Groebner basis of the Serre relations after normalisation:\n%o\n", G;
printf "G2max: dimension of the solution scheme %o, number of solutions over the closure: %o\n",
    Dimension(I), Dimension(I) eq 0 select #Variety(I, AlgebraicClosure(F)) else -1;
pts := Variety(I);
printf "G2max: solutions over F_7: %o\n", pts;
assert #pts ge 1;
for pt in pts do
    ev := func< x | L![ Evaluate(c, [ pt[i] : i in [1..6] ]) : c in x ] >;
    Ea := ev(ea); Eb := ev(eb); Fa := ev(fa); Fb := ev(fb);
    X := sub< L | [ Ea, Eb, Fa, Fb ] >;
    printf "G2max: generated subalgebra has dimension %o\n", Dimension(X);
    m := AssociativeArray();
    E11 := Ea*Eb; E21 := Ea*E11; E31 := Ea*E21; E32 := Eb*E31;
    F11 := Fa*Fb; F21 := Fa*F11; F31 := Fa*F21; F32 := Fb*F31;
    m[[1,0]] := <Ea, Fa>; m[[0,1]] := <Eb, Fb>; m[[1,1]] := <E11, F11>;
    m[[2,1]] := <E21, F21>; m[[3,1]] := <E31, F31>; m[[3,2]] := <E32, F32>;
    assert forall{ k : k in Keys(m) | m[k][1] ne 0 and m[k][2] ne 0 };
    ok, d := NFCheckSubalgebra(S, [* m *], hX);
    assert ok and d eq 14 and Dimension(X) eq 14;
    // irreducible on V26: no proper nonzero submodule
    Mats := [ NFVMatrix(S, x) : x in [ Ea, Eb, Fa, Fb ] ];
    Mod := RModule(Mats);
    printf "G2max: V26 restricted to the subalgebra irreducible: %o\n", IsIrreducible(Mod);
    cls := NFFactorClasses(S, QG2, m : Exceptional := true);
    rows := NFFusion(Ref, [* cls *]);
    printf "FUSION F4 G2 p=7 dimLieX=14\n";
    for r in rows do printf "ROW F4 G2 p=7 | %o | %o\n", r[1], r[2]; end for;
    // the grading by the cocharacter 2 rho^vee of G2
    for cl in cls do
        e := cl[3][1];
        printf "G2max: class %o: V26 blocks %o, e^[7] = 0 on V26: %o\n", cl[1],
            NFJordanString(NFJordan(NFVMatrix(S, e))), NFVMatrix(S, e)^7 eq 0;
    end for;
end for;
quit;
