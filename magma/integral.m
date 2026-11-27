// integral.m
// Integral models of a semisimple subgroup X (a product of simple factors)
// and the fusion of its nilpotent and unipotent classes.
//
// The root elements of Lie(X) are found in characteristic 0, over Q or a
// quadratic field K.  For a prime P of K over p, every conjugate by T(K) for
// which all root elements of X are P-integral and nonzero modulo P is found
// (a "model", recorded by the valuations nu_i of alpha_i(t)).  Its reduction gives
//   - Lie(X) in characteristic p: the span of the reduced root elements and Lie(T_X);
//   - the root groups of X: x(1) = sum_k (E^k/k! mod P), when the divided
//     powers are P-integral.
// Rows are printed as ROW (nilpotent) and UROW (unipotent).

// <order, prime, residue field, reduction map, uniformiser>
function NFRedSetups(K, p)
    if K cmpeq QQ then return [* <0, p, GF(p), 0, QQ!p> *]; end if;
    O := MaximalOrder(K);
    out := [* *];
    for t in Decomposition(O, p) do
        Fq, red := ResidueClassField(t[1]);
        Append(~out, <O, t[1], Fq, red, K!UniformizingElement(t[1])>);
    end for;
    return out;
end function;

function NFVal(R, x)
    return Valuation(x, R[2]);
end function;

function NFRed(R, x)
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

// reduction of a matrix with P-integral entries
function NFRedMatrix(R, M)
    Fq := R[3];
    if R[1] cmpeq 0 then
        den := LCM([ Denominator(x) : x in Eltseq(M) ]);
        return (Fq!den)^-1*ChangeRing(ChangeRing(den*M, ZZ), Fq);
    end if;
    return Matrix(Fq, Nrows(M), Ncols(M), [ NFRed(R, x) : x in Eltseq(M) ]);
end function;

function NFIsIntegralMatrix(R, M)
    if R[1] cmpeq 0 then
        return LCM([ Denominator(x) : x in Eltseq(M) ]) mod R[2] ne 0;
    end if;
    return forall{ x : x in Eltseq(M) | x eq 0 or NFVal(R, x) ge 0 };
end function;

// all nu such that scaling the coordinate at the root beta by pi^<beta,nu>
// makes every root element of X integral and primitive at R; second value:
// false if the roots met by the simple root elements contain no basis of the
// root lattice (then nu = 0 alone is tested)
function NFModels(Q, QX, m, R)
    rk := Q`rank; N := #Q`pos;
    neg := func< j | j le N select j + N else j - N >;
    tab := [];
    for g in QX`pos do for t in [1,2] do
        c := Eltseq(m[g][t]);
        Append(~tab, [ <Q`roots[j], NFVal(R, c[j])> : j in [1..2*N] | c[j] ne 0 ]);
    end for; end for;
    good := function(nu)
        for row in tab do
            mn := Minimum([ t[2] + &+[ t[1][i]*nu[i] : i in [1..rk] ] : t in row ]);
            if mn ne 0 then return false; end if;
        end for;
        return true;
    end function;
    rng := AssociativeArray();
    for g in QX`pos do
        if &+g ne 1 then continue; end if;
        ce := Eltseq(m[g][1]); cf := Eltseq(m[g][2]);
        for j in [1..2*N] do
            if ce[j] ne 0 and cf[neg(j)] ne 0 then
                lo := -NFVal(R, ce[j]); hi := NFVal(R, cf[neg(j)]);
                if j le N then key := Q`pos[j]; r := { lo .. hi }; else key := Q`pos[j-N]; r := { -hi .. -lo }; end if;
                rng[key] := IsDefined(rng, key) select rng[key] meet r else r;
            end if;
        end for;
    end for;
    keys := [ b : b in Keys(rng) ];
    // a basis of the root lattice among the keys (greedy, then checked)
    best := [];
    for b in keys do
        if Rank(Matrix(ZZ, best cat [ b ])) eq #best + 1 then
            if #best + 1 lt rk or Abs(Determinant(Matrix(ZZ, best cat [ b ]))) eq 1 then Append(~best, b); end if;
        end if;
        if #best eq rk then break; end if;
    end for;
    if #best lt rk and #keys ge rk then
        for T in Subsets({1..#keys}, rk) do
            if Abs(Determinant(Matrix(ZZ, [ keys[i] : i in T ]))) eq 1 then best := [ keys[i] : i in T ]; break; end if;
        end for;
    end if;
    zero := [ 0 : i in [1..rk] ];
    if #best lt rk or Abs(Determinant(Matrix(ZZ, best))) ne 1 then
        return good(zero) select [ zero ] else [], false;
    end if;
    Binv := Matrix(QQ, best)^-1;
    out := [];
    for c in CartesianProduct([ {@ x : x in Sort(SetToSequence(rng[b])) @} : b in best ]) do
        nu := Eltseq(Binv*Matrix(QQ, rk, 1, [ c[i] : i in [1..rk] ]));
        nu := [ ZZ!x : x in nu ];
        if good(nu) then Append(~out, nu); end if;
    end for;
    return out, true;
end function;

function NFClassesOfFactor(S, X, mf, OwnForm)
    nm := X`name;
    if nm[1] eq "A" then return NFTypeAClasses(S, X, mf); end if;
    if nm in ["G2","F4"] then return NFExceptionalClasses(S, X, mf); end if;
    if IsDefined(OwnForm, nm) then return NFFactorClasses(S, X, mf : Form := <nm[1], OwnForm[nm]>, MaxG := 3); end if;
    return NFFactorClasses(S, X, mf : MaxG := 3);
end function;

function UClassesOfFactor(URef, X, OwnUQ, OwnForm, gel)
    nm := X`name; U := URef`U; p := U`S`p;
    if nm[1] eq "A" then
        return UTypeA(U, X`rank, [ gel[[ (i eq j) select 1 else 0 : i in [1..X`rank] ]] : j in [1..X`rank] ]);
    end if;
    if nm in ["G2","F4"] then return UExceptional(U, X, OwnUQ[nm], p, gel); end if;
    return UClassical(URef, X, OwnUQ[nm], OwnForm[nm], gel, 3);
end function;

// nilpotent rows from the reduced root maps mp (root of the product -> <E, F>)
function NFIntegralRows(Ref, facs, mp, rX, OwnForm)
    S := Ref`S;
    factors := [* NFClassesOfFactor(S, f[1], NFFactorRootMap(mp, f, rX), OwnForm) : f in facs *];
    return [ <r[1], r[2]> : r in NFFusion(Ref, factors) ];
end function;

// unipotent rows from the root group elements gel (root of the product -> pair of matrices)
function NFIntegralURows(URef, facs, gel, rX, OwnUQ, OwnForm)
    U := URef`U;
    ufactors := [* UClassesOfFactor(URef, f[1], OwnUQ, OwnForm, NFFactorRootMap(gel, f, rX)) : f in facs *];
    nf := #ufactors; urows := [];
    for c in CartesianProduct([ {@ x : x in [0..#f] @} : f in ufactors ]) do
        cc := [ c[i] : i in [1..nf] ];
        if forall{ x : x in cc | x eq 0 } then continue; end if;
        u := <U`IV, U`IA>; lab := [];
        for i in [1..nf] do
            if cc[i] eq 0 then Append(~lab, "0");
            else u := mulU(u, ufactors[i][cc[i]][2]); Append(~lab, ufactors[i][cc[i]][1]); end if;
        end for;
        Append(~urows, <lab, NFURecognise(URef, u)>);
    end for;
    return urows;
end function;

// maps: root maps of X in characteristic 0 over K (SK = the algebra over K);
// lam[s] = the simple coroot h_s of X in the simple coroots of G
procedure NFRunIntegralMaps(Q, UQ, PQ, facs, K, SK, maps, lam, gname, name, primes, OwnUQ, OwnForm)
    LK := SK`L; n := Q`n; N := #Q`pos; rX := PQ`rank; rk := Q`rank;
    for p in primes do
        tp := Cputime();
        allrows := [* *]; allurows := [* *]; descr := [];
        for im in [1..#maps] do
          m0 := maps[im];
          Rs := NFRedSetups(K, p);
          for iR in [1..#Rs] do
            R := Rs[iR]; Fq := R[3]; pi := R[5];
            nus, viaT := NFModels(Q, PQ, m0, R);
            for nu in nus do
                sc := func< e | LK![ (j le 2*N) select c[j]*pi^(&+[ Q`roots[j][i]*nu[i] : i in [1..rk] ]) else c[j]
                                     : j in [1..n] ] where c is Eltseq(e) >;
                m := AssociativeArray();
                for g in PQ`pos do m[g] := < sc(m0[g][1]), sc(m0[g][2]) >; end for;
                Ref := NFReference(Q, p : Field := Fq); S := Ref`S; L := S`L;
                mp := AssociativeArray();
                for g in PQ`pos do
                    mp[g] := < L![ NFRed(R, x) : x in Eltseq(m[g][1]) ], L![ NFRed(R, x) : x in Eltseq(m[g][2]) ] >;
                    assert mp[g][1] ne 0 and mp[g][2] ne 0;
                end for;
                hXp := [ &+[ (Fq!lam[s][i])*L.(2*N+i) : i in [1..rk] ] : s in [1..rX] ];
                ok, d := NFCheckSubalgebra(S, [* mp *], hXp);
                assert ok and d eq PQ`n;
                rows := NFIntegralRows(Ref, facs, mp, rX, OwnForm);
                // unipotent side: divided powers of the root elements over K
                DV := AssociativeArray(); DA := AssociativeArray(); allint := true;
                for g in PQ`pos do
                    Ms := gname eq "E8" select [* <NFAd(SK, m[g][1]), 2> *]
                          else [* <NFVMatrix(SK, m[g][1]), 1>, <NFAdMatrix(LK, m[g][1]), 2> *];
                    for M in Ms do
                        pw := [ M[1]^0 ]; k := 0;
                        while true do
                            k +:= 1; nx := pw[#pw]*M[1]/k;
                            if nx eq 0 then break; end if;
                            Append(~pw, nx);
                        end while;
                        if exists{ X : X in pw | not NFIsIntegralMatrix(R, X) } then allint := false; end if;
                        if M[2] eq 1 then DV[g] := pw; else DA[g] := pw; end if;
                    end for;
                    if gname eq "E8" then DV[g] := DA[g]; end if;
                end for;
                urows := [];
                if allint then
                    URef := NFUReference(Q, UQ, p : Field := Fq, Perms := 1);
                    gel := AssociativeArray();
                    for g in PQ`pos do
                        a := &+[ NFRedMatrix(R, M) : M in DA[g] ];
                        gel[g] := < gname eq "E8" select a else &+[ NFRedMatrix(R, M) : M in DV[g] ], a >;
                    end for;
                    urows := NFIntegralURows(URef, facs, gel, rX, OwnUQ, OwnForm);
                end if;
                Append(~allrows, rows); Append(~allurows, urows);
                Append(~descr, Sprintf("solution %o, prime %o of %o over %o, nu = %o%o, divided powers integral %o",
                    im, iR, #Rs, p, nu, viaT select "" else " (only nu = 0 tested)", allint));
            end for;
          end for;
        end for;
        printf "%o < %o p=%o: %o integral models (%o s)\n", name, gname, p, #descr, Cputime(tp);
        for dsc in descr do printf "   %o\n", dsc; end for;
        if #descr eq 0 then continue; end if;
        same := forall{ i : i in [2..#descr] | allrows[i] eq allrows[1] };
        usame := forall{ i : i in [2..#descr] | allurows[i] eq allurows[1] };
        printf "%o < %o p=%o: all models give the same nilpotent fusion %o, the same unipotent fusion %o\n", name, gname, p, same, usame;
        for i in [1..#descr] do
            if i gt 1 and allrows[i] eq allrows[1] and allurows[i] eq allurows[1] then continue; end if;
            nm := i eq 1 select name else name cat "/model" cat IntegerToString(i);
            for r in allrows[i] do printf "ROW %o %o p=%o | %o | %o\n", gname, nm, p, r[1], r[2]; end for;
            for r in allurows[i] do printf "UROW %o %o p=%o | %o | %o\n", gname, nm, p, r[1], r[2]; end for;
        end for;
    end for;
end procedure;

// PQ, facs from NFProductQ; emb from a torus search; gname = name of G for the rows
procedure NFRunIntegral(Q, UQ, PQ, facs, emb, gname, name, primes, OwnUQ, OwnForm)
    S0 := NFPSetup(Q, 0 : Field := QQ);
    t0 := Cputime();
    maps, hX, report, I := NFChevalleySolve(S0, PQ, emb);
    printf "%o < %o in characteristic 0 (%o s): %o\n", name, gname, Cputime(t0), report;
    K := QQ; SK := S0;
    if #maps eq 0 then
        if I cmpeq 0 then return; end if;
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
        if K cmpeq QQ then printf "%o < %o: no solution found\n", name, gname; return; end if;
        printf "%o < %o: the solutions are defined over %o\n", name, gname, K;
        SK := NFPSetup(Q, 0 : Field := K);
        maps, hX, report := NFChevalleySolve(SK, PQ, emb);
    end if;
    assert #maps ge 1;
    NFRunIntegralMaps(Q, UQ, PQ, facs, K, SK, maps, emb[2], gname, name, primes, OwnUQ, OwnForm);
end procedure;
