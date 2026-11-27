// unipotent.m
// Unipotent elements as pairs <matrix on V_min, matrix on Lie(G)>, both as
// right actions, so that matrix products follow group products.
// x_beta(1) acts as sum_k rho(e_beta)^k / k!, computed over Q on the
// admissible lattice and then reduced modulo p; no division is performed in
// characteristic p.

NFUQFmt := recformat< EV, EA >;
NFUFmt := recformat< S, XV, XA, IV, IA >;

// the divided powers M^k/k!, k >= 0, of an integral nilpotent matrix
// (integrality asserted), as integer matrices
function NFDividedPowers(M)
    MZ := ChangeRing(M, ZZ);
    r := Nrows(MZ);
    out := [ MZ^0 ]; P := MZ^0; k := 0;
    while true do
        k +:= 1; P := P*MZ;
        if P eq 0 then break; end if;
        s := Eltseq(P);
        assert forall{ c : c in s | c mod k eq 0 };
        P := Matrix(ZZ, r, r, [ c div k : c in s ]);
        Append(~out, P);
    end while;
    return out;
end function;

function NFExpQ(M)
    return &+NFDividedPowers(M);
end function;

function NFUQSetup(Q)
    n := Q`n; N := #Q`pos;
    EV := []; EA := [];
    for j in [1..N] do
        Append(~EV, NFExpQ(Q`VQ[j]));
        if Q`name eq "E8" then
            Append(~EA, EV[j]);      // V_min is Lie(G)
        else
            MA := Matrix(QQ, n, n, &cat[ Eltseq(Vector(QQ, Eltseq(Q`QB[i]*Q`QB[j]))*Q`QBinv) : i in [1..n] ]);
            Append(~EA, NFExpQ(MA));
        end if;
    end for;
    return rec< NFUQFmt | EV := EV, EA := EA >;
end function;

function NFUSetup(S, UQ)
    F := S`F;
    XV := [ ChangeRing(M, F) : M in UQ`EV ];
    XA := [ ChangeRing(M, F) : M in UQ`EA ];
    return rec< NFUFmt | S := S, XV := XV, XA := XA, IV := XV[1]^0, IA := XA[1]^0 >;
end function;

// product of x_beta(1) over the positive roots with the given indices, in order
function NFUProduct(U, idxs)
    v := U`IV; a := U`IA;
    for j in idxs do v := v*U`XV[j]; a := a*U`XA[j]; end for;
    return <v, a>;
end function;

function NFUInvariant(U, u)
    L := U`S`L;
    A := u[2] - U`IA;
    K := Nullspace(A);
    C := sub< L | [ L!Eltseq(b) : b in Basis(K) ] >;
    assert Dimension(C) eq Dimension(K);          // the fixed points form a subalgebra
    ds := [ Dimension(C) ]; D := C;
    while true do
        D2 := D*D;
        if Dimension(D2) eq Dimension(D) then break; end if;
        Append(~ds, Dimension(D2)); D := D2;
        if Dimension(D) eq 0 then break; end if;
    end while;
    ls := [ Dimension(C) ]; D := C;
    while true do
        D2 := C*D;
        if Dimension(D2) eq Dimension(D) then break; end if;
        Append(~ls, Dimension(D2)); D := D2;
        if Dimension(D) eq 0 then break; end if;
    end while;
    return < NFJordan(u[1] - U`IV), NFJordan(A), ds, ls >;
end function;

// Reference table of unipotent classes of G.  The class named Y is the class
// of the product of x_beta(1) over the roots of Stewart's representative of
// the nilpotent orbit Y (an assumption in bad characteristic; see README).
// Labels whose products have equal invariants are merged and reported.
NFURefFmt := recformat< U, labels, invs, merged, orderfree >;

// Perms = 0: every ordering of each product is checked; Perms = k > 0: k random orderings.
function NFUReference(Q, UQ, p : Degree := 1, Perms := 0, Field := 0)
    S := NFPSetup(Q, p : Degree := Degree, Field := Field);
    U := NFUSetup(S, UQ);
    labels := ["1"]; invs := [* NFUInvariant(U, <U`IV, U`IA>) *];
    merged := []; orderfree := true;
    for row in NFReps[Q`name] do
        if not NFRowApplies(row, p) then continue; end if;
        idxs := [ NFRootIndex(Q, a) : a in row[2] ];
        inv := NFUInvariant(U, NFUProduct(U, idxs));
        perms := Perms eq 0 select [ g : g in Sym(#idxs) ] else [ Random(Sym(#idxs)) : k in [1..Perms] ];
        for g in perms do
            if NFUInvariant(U, NFUProduct(U, [ idxs[i^g] : i in [1..#idxs] ])) ne inv then
                orderfree := false;
            end if;
        end for;
        k := 0;
        for j in [1..#invs] do if invs[j] eq inv then k := j; break; end if; end for;
        if k eq 0 then Append(~labels, row[1]); Append(~invs, inv);
        else
            Append(~merged, <row[1], labels[k]>);
            // keep the name without the characteristic superscript
            if labels[k][1] eq "(" and row[1][1] ne "(" then labels[k] := row[1]; end if;
        end if;
    end for;
    return rec< NFURefFmt | U := U, labels := labels, invs := invs, merged := merged, orderfree := orderfree >;
end function;

function NFURecognise(URef, u)
    inv := NFUInvariant(URef`U, u);
    hits := [ i : i in [1..#URef`labels] | URef`invs[i] eq inv ];
    if #hits ne 1 then return "?", inv; end if;
    return URef`labels[hits[1]], inv;
end function;

// In characteristic 2, for u in Sp(V) or O(V): for each Jordan block size m
// of N = u - 1, whether v -> beta(N^(m-1) v, v) vanishes identically on
// ker N^m (0) or not (1).  J is the integral invariant form.
function NFUEpsilon(J, N)
    F := BaseRing(N);
    J2 := ChangeRing(J, F);
    out := [];
    for t in NFJordan(N) do
        m := t[1];
        B := BasisMatrix(Nullspace(N^m));
        G := B*N^(m-1)*J2*Transpose(B);
        zero := forall{ i : i in [1..Nrows(G)] | G[i][i] eq 0 } and G + Transpose(G) eq 0;
        Append(~out, <m, zero select 0 else 1>);
    end for;
    return out;
end function;
