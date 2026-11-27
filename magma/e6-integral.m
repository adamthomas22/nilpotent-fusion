// e6-integral.m : G2 (p ne 7) and A2 (p >= 5) in E6 through integral models.
//
// The root elements of Lie(X) are found in characteristic 0, over Q or a
// quadratic field K.  For a prime P of K over p, every conjugate by T(K) for
// which all root elements of X are P-integral and nonzero modulo P is found
// (a "model"; the conjugating element is recorded by the valuations nu_i of
// alpha_i(t)).  The reduction of a model gives
//   - Lie(X) in characteristic p: the span of the reduced root elements and Lie(T_X);
//   - the root groups of X: x(1) = sum_k (E^k/k! mod P), when the divided
//     powers are P-integral.
// Rows are printed as ROW (nilpotent) and UROW (unipotent).
load "core.m";
load "data.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";
load "fold.m";
load "torus.m";
load "chevalley.m";
load "unipotent.m";
load "ufactor.m";

Q := NFQSetup("E6"); UQ := NFUQSetup(Q);
OwnQ := AssociativeArray(); OwnUQ := AssociativeArray();
for t in ["A2","G2"] do OwnQ[t] := NFQSetup(t); OwnUQ[t] := NFUQSetup(OwnQ[t]); end for;
order := [4,2,3,5,1,6];
tG2 := NFTorusSearch(Q, OwnQ["G2"], [ [0,1], [1,1] ], [ [2,0] ], order);
tA2 := NFTorusSearch(Q, OwnQ["A2"], [ [1,1], [4,1], [1,4] ], [ [2,2] ], order);

// <order, prime, residue field, reduction map, uniformiser>
function RedSetups(K, p)
    if K cmpeq QQ then return [* <0, p, GF(p), 0, QQ!p> *]; end if;
    O := MaximalOrder(K);
    out := [* *];
    for t in Decomposition(O, p) do
        Fq, red := ResidueClassField(t[1]);
        Append(~out, <O, t[1], Fq, red, K!UniformizingElement(t[1])>);
    end for;
    return out;
end function;

function Val(R, x)          // valuation of a nonzero element
    return Valuation(x, R[2]);
end function;

function Red(R, x)
    Fq := R[3];
    if x eq 0 then return Fq!0; end if;
    if R[1] cmpeq 0 then return Fq!x; end if;
    O := R[1]; P := R[2]; red := R[4];
    d := Denominator(x);
    if Valuation(O!d, P) eq 0 then return red(O!(d*x))/red(O!d); end if;
    D := (1*O) meet (x*O)^-1;
    for g in Generators(D) do
        if Valuation(g, P) eq 0 then return red(O!(g*x))/red(O!g); end if;
    end for;
    error "reduction failed";
end function;

// all nu in Z^rank such that scaling the coordinate at the root beta by
// pi^<beta,nu> makes every root element of X integral and primitive at R
function Models(Q, QX, m, R)
    rk := Q`rank; N := #Q`pos;
    // valuations: for each root element a list of <root of G, valuation>
    tab := [];
    for g in QX`pos do for t in [1,2] do
        c := Eltseq(m[g][t]);
        Append(~tab, [ <Q`roots[j], Val(R, c[j])> : j in [1..2*N] | c[j] ne 0 ]);
    end for; end for;
    // ranges of <beta,nu> from the simple root elements e_j and f_j
    rng := AssociativeArray();
    for g in QX`pos do
        if &+g ne 1 then continue; end if;
        ce := Eltseq(m[g][1]); cf := Eltseq(m[g][2]);
        for j in [1..N] do
            if ce[j] ne 0 and cf[N+j] ne 0 then rng[Q`pos[j]] := [ -Val(R, ce[j]) .. Val(R, cf[N+j]) ]; end if;
        end for;
    end for;
    keys := [ b : b in Keys(rng) ];
    best := []; found := false;
    for T in Subsets({1..#keys}, rk) do
        if Abs(Determinant(Matrix(ZZ, [ keys[i] : i in T ]))) eq 1 then best := [ keys[i] : i in T ]; found := true; break; end if;
    end for;
    assert found;
    Binv := Matrix(QQ, best)^-1;
    out := [];
    for c in CartesianProduct([ {@ x : x in rng[b] @} : b in best ]) do
        // <best[i], nu> = c[i]
        nu := Eltseq(Binv*Matrix(QQ, rk, 1, [ c[i] : i in [1..rk] ]));
        nu := [ ZZ!x : x in nu ];
        ok := true;
        for row in tab do
            mn := Minimum([ t[2] + &+[ t[1][i]*nu[i] : i in [1..rk] ] : t in row ]);
            if mn ne 0 then ok := false; break; end if;
        end for;
        if ok then Append(~out, nu); end if;
    end for;
    return out;
end function;

procedure RunIntegral(Q, UQ, QX, UQX, emb, name, primes)
    S0 := NFPSetup(Q, 0 : Field := QQ);
    maps, hX, report, I := NFChevalleySolve(S0, QX, emb);
    printf "%o < E6 in characteristic 0: %o\n", name, report;
    K := QQ; SK := S0;
    if #maps eq 0 then
        P := Generic(I);
        for i in [1..Rank(P)] do
            f := UnivariatePolynomial(UnivariateEliminationIdealGenerator(I, i));
            fac := Factorisation(f);
            if exists(t){ t : t in fac | Degree(t[1]) gt 1 } then
                assert Degree(t[1]) eq 2;
                dd := Discriminant(t[1]);
                K := QuadraticField(SquarefreeFactorization(Numerator(dd)*Denominator(dd))); break;
            end if;
        end for;
        printf "%o < E6: the two solutions are defined over %o\n", name, K;
        SK := NFPSetup(Q, 0 : Field := K);
        maps, hX, report := NFChevalleySolve(SK, QX, emb);
    end if;
    assert #maps ge 1;
    LK := SK`L; n := Q`n; N := #Q`pos; rX := QX`rank; rk := Q`rank;
    lam := emb[2];
    for p in primes do
        allrows := [* *]; allurows := [* *]; descr := [];
        for im in [1..#maps] do
          m0 := maps[im];
          Rs := RedSetups(K, p);
          for iR in [1..#Rs] do
            R := Rs[iR]; Fq := R[3]; pi := R[5];
            nus := Models(Q, QX, m0, R);
            for nu in nus do
                // the conjugate by t with alpha_i(t) = pi^nu_i
                sc := func< e | LK![ (j le 2*N) select c[j]*pi^(&+[ Q`roots[j][i]*nu[i] : i in [1..rk] ]) else c[j]
                                     : j in [1..n] ] where c is Eltseq(e) >;
                m := AssociativeArray();
                for g in QX`pos do m[g] := < sc(m0[g][1]), sc(m0[g][2]) >; end for;
                Ref := NFReference(Q, p : Field := Fq); S := Ref`S; L := S`L;
                mp := AssociativeArray();
                for g in QX`pos do
                    mp[g] := < L![ Red(R, x) : x in Eltseq(m[g][1]) ], L![ Red(R, x) : x in Eltseq(m[g][2]) ] >;
                    assert mp[g][1] ne 0 and mp[g][2] ne 0;
                end for;
                hXp := [ &+[ (Fq!lam[s][i])*L.(2*N+i) : i in [1..rk] ] : s in [1..rX] ];
                ok, d := NFCheckSubalgebra(S, [* mp *], hXp);
                assert ok and d eq QX`n;
                if QX`name eq "G2" then cls := NFExceptionalClasses(S, QX, mp); else cls := NFTypeAClasses(S, QX, mp); end if;
                rows := [ <r[1], r[2]> : r in NFFusion(Ref, [* cls *]) ];
                // unipotent side: divided powers of the root elements
                DV := AssociativeArray(); DA := AssociativeArray(); allint := true;
                for g in QX`pos do
                    for M in [* <NFVMatrix(SK, m[g][1]), 1>, <NFAdMatrix(LK, m[g][1]), 2> *] do
                        pw := [ M[1]^0 ]; k := 0;
                        while true do
                            k +:= 1; nx := pw[#pw]*M[1]/k;
                            if nx eq 0 then break; end if;
                            Append(~pw, nx);
                        end while;
                        if exists{ x : x in &cat[ Eltseq(X) : X in pw ] | x ne 0 and Val(R, x) lt 0 } then allint := false; end if;
                        if M[2] eq 1 then DV[g] := pw; else DA[g] := pw; end if;
                    end for;
                end for;
                urows := [];
                if allint then
                    URef := NFUReference(Q, UQ, p : Field := Fq, Perms := 1); U := URef`U;
                    redm := func< M | Matrix(Fq, Nrows(M), Ncols(M), [ Red(R, x) : x in Eltseq(M) ]) >;
                    gel := AssociativeArray();
                    for g in QX`pos do
                        gel[g] := < &+[ redm(M) : M in DV[g] ], &+[ redm(M) : M in DA[g] ] >;
                    end for;
                    if QX`name eq "G2" then
                        ucls := UExceptional(U, QX, UQX, p, gel);
                    else
                        ucls := UTypeA(U, rX, [ gel[[ (i eq j) select 1 else 0 : i in [1..rX] ]] : j in [1..rX] ]);
                    end if;
                    urows := [ <t[1], NFURecognise(URef, t[2])> : t in ucls ];
                end if;
                Append(~allrows, rows); Append(~allurows, urows);
                Append(~descr, Sprintf("solution %o, prime %o of %o over %o, nu = %o, divided powers integral %o",
                    im, iR, #Rs, p, nu, allint));
            end for;
          end for;
        end for;
        printf "%o < E6 p=%o: %o integral models\n", name, p, #descr;
        for dsc in descr do printf "   %o\n", dsc; end for;
        if #descr eq 0 then continue; end if;
        same := forall{ i : i in [2..#descr] | allrows[i] eq allrows[1] };
        usame := forall{ i : i in [2..#descr] | allurows[i] eq allurows[1] };
        printf "%o < E6 p=%o: all models give the same nilpotent fusion %o, the same unipotent fusion %o\n", name, p, same, usame;
        for i in [1..#descr] do
            if i gt 1 and allrows[i] eq allrows[1] and allurows[i] eq allurows[1] then continue; end if;
            nm := i eq 1 select name else name cat "/model" cat IntegerToString(i);
            for r in allrows[i] do printf "ROW E6 %o p=%o | %o | %o\n", nm, p, r[1], r[2]; end for;
            for r in allurows[i] do printf "UROW E6 %o p=%o | [ %o ] | %o\n", nm, p, r[1], r[2]; end for;
        end for;
    end for;
end procedure;

RunIntegral(Q, UQ, OwnQ["G2"], OwnUQ["G2"], tG2[1], "G2", [2,3,5,11,13]);
RunIntegral(Q, UQ, OwnQ["A2"], OwnUQ["A2"], tA2[1], "A2", [5,7,11,13]);
quit;
