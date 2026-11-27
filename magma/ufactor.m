// ufactor.m
// Unipotent classes of the factors of X as elements of G (pairs of matrices
// on V_min and Lie(G)); shared by e6-unipotent.m and e6-integral.m.

mulU := func< x, y | < x[1]*y[1], x[2]*y[2] > >;

// product of x_beta(+-1) over the commuting roots in a fold vector
function UFoldElement(U, vec)
    u := <U`IV, U`IA>;
    for j in [1..#U`XV] do
        c := vec[j];
        if c eq 0 then continue; end if;
        assert c eq 1 or c eq -1;
        if c eq 1 then u := <u[1]*U`XV[j], u[2]*U`XA[j]>;
        else u := <u[1]*U`XV[j]^-1, u[2]*U`XA[j]^-1>; end if;
    end for;
    return u;
end function;

// classes of a type A factor: products of simple root elements, by partition
function UTypeA(U, n, gel)          // gel[i] = G-level element of the i-th simple root
    out := [* *];
    for lam in Partitions(n+1) do
        if #lam eq n+1 then continue; end if;
        cuts := { &+lam[1..j] : j in [1..#lam] };
        u := <U`IV, U`IA>;
        for i in [1..n] do if i notin cuts then u := mulU(u, gel[i]); end if; end for;
        J := [ <m, #[ x : x in lam | x eq m ]> : m in Reverse(Sort(SetToSequence(Set(lam)))) ];
        Append(~out, <"[" cat NFJordanString(J) cat "]", u>);
    end for;
    return out;
end function;

// classes of an exceptional factor: products over Stewart's root sets, named in the own group
function UExceptional(U, QX, UQX, p, gel : Perms := 0)   // gel: own positive root -> G-level element
    URefX := NFUReference(QX, UQX, p : Perms := Perms);
    out := [* *]; seen := {};
    for row in NFReps[QX`name] do
        if not NFRowApplies(row, p) then continue; end if;
        idxs := [ NFRootIndex(QX, a) : a in row[2] ];
        lab := NFURecognise(URefX, NFUProduct(URefX`U, idxs));
        assert lab ne "?";
        if lab in seen then continue; end if;
        Include(~seen, lab);
        u := <U`IV, U`IA>;
        for j in idxs do u := mulU(u, gel[QX`pos[j]]); end for;
        Append(~out, <lab, u>);
    end for;
    return out;
end function;

// classes of a classical factor in good characteristic: partitions on the natural module
function UBrute(URef, QX, UQX, p, gel, cap)
    UX := NFUSetup(NFPSetup(QX, p), UQX);
    U := URef`U;
    owninv := [* *]; elts := [* *];
    for s in NFIndependentSubsets(QX`pos, QX`rank) do
        if #s eq 0 then continue; end if;
        inv := NFUInvariant(UX, NFUProduct(UX, s));
        k := 0;
        for j in [1..#owninv] do if owninv[j] eq inv then k := j; break; end if; end for;
        if k ne 0 and #elts[k] ge cap then continue; end if;
        u := <U`IV, U`IA>;
        for j in s do u := mulU(u, gel[QX`pos[j]]); end for;
        if k eq 0 then Append(~owninv, inv); Append(~elts, [* u *]); else Append(~elts[k], u); end if;
    end for;
    out := [* *];
    nat := [ "[" cat NFJordanString(inv[1]) cat "]" : inv in owninv ];
    assert #Set(nat) eq #nat;
    for j in [1..#owninv] do
        labs := { NFURecognise(URef, u) : u in elts[j] };
        if #labs ne 1 then printf "  NOTE (unipotent): own class %o meets several G-classes: %o\n", nat[j], labs; end if;
        Append(~out, <nat[j], elts[j][1]>);
    end for;
    return out;
end function;

procedure URows(URef, name, p, factors)
    nf := #factors; U := URef`U;
    for c in CartesianProduct([ {@ x : x in [0..#f] @} : f in factors ]) do
        cc := [ c[i] : i in [1..nf] ];
        if forall{ x : x in cc | x eq 0 } then continue; end if;
        u := <U`IV, U`IA>; lab := [];
        for i in [1..nf] do
            if cc[i] eq 0 then Append(~lab, "0");
            else u := mulU(u, factors[i][cc[i]][2]); Append(~lab, factors[i][cc[i]][1]); end if;
        end for;
        printf "ROW E6 %o p=%o | %o | %o\n", name, p, lab, NFURecognise(URef, u);
    end for;
end procedure;

// classes of a classical factor: Jordan type on the natural module, with the
// index eps in characteristic 2 (J = integral invariant form) and a number
// when several classes share these data
function UClassical(URef, QX, UQX, J, gel, cap)
    U := URef`U; p := U`S`p;
    UX := NFUSetup(NFPSetup(QX, p), UQX);
    owninv := [* *]; elts := [* *];
    for s in NFIndependentSubsets(QX`pos, QX`rank) do
        if #s eq 0 then continue; end if;
        ux := NFUProduct(UX, s);
        inv := NFUInvariant(UX, ux);
        if p eq 2 then inv := < inv[1], inv[2], inv[3], inv[4], NFUEpsilon(J, ux[1] - UX`IV) >; end if;
        k := 0;
        for j in [1..#owninv] do if owninv[j] eq inv then k := j; break; end if; end for;
        if k ne 0 and #elts[k] ge cap then continue; end if;
        u := <U`IV, U`IA>;
        for j in s do u := mulU(u, gel[QX`pos[j]]); end for;
        if k eq 0 then Append(~owninv, inv); Append(~elts, [* u *]); else Append(~elts[k], u); end if;
    end for;
    nat := [ "[" cat NFJordanString(inv[1]) cat "]" cat (p eq 2 select "{eps " cat NFChiString(inv[5]) cat "}" else "") : inv in owninv ];
    out := [* *];
    for j in [1..#owninv] do
        same := [ i : i in [1..#owninv] | nat[i] eq nat[j] ];
        label := nat[j];
        if #same gt 1 then label cat:= "#" cat IntegerToString(Index(same, j)); end if;
        labs := { NFURecognise(URef, u) : u in elts[j] };
        if #labs ne 1 then printf "  NOTE (unipotent): own class %o meets several G-classes: %o\n", label, labs; end if;
        Append(~out, <label, elts[j][1]>);
    end for;
    return out;
end function;