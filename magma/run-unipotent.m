// run-unipotent.m : unipotent fusion for the maximal-rank subgroups, by the
// same method, for comparison with the nilpotent tables; and the maximal
// G2 < F4 at p = 7.
load "core.m";
load "data.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";
load "unipotent.m";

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

OwnQ := AssociativeArray(); OwnUQ := AssociativeArray(); OwnForm := AssociativeArray();
for t in ["A1","A2","B4","C4","C3"] do
    OwnQ[t] := NFQSetup(t); OwnUQ[t] := NFUQSetup(OwnQ[t]);
end for;
for t in ["B4","C4"] do OwnForm[t] := NFInvariantForm(OwnQ[t]); end for;

// own classes of products of root elements of one factor
function UFactorClasses(URef, type, base)
    Q := URef`U`S`Q; p := URef`U`S`p;
    QX := OwnQ[type];
    UX := NFUSetup(NFPSetup(QX, p), OwnUQ[type]);
    b := [ [ StringToInteger(a[i]) : i in [1..#a] ] : a in base ];
    gidx := [ Q`idx[[ &+[ g[i]*b[i][j] : i in [1..QX`rank] ] : j in [1..Q`rank] ]] : g in QX`pos ];
    useEps := p eq 2 and IsDefined(OwnForm, type);
    owninv := [* *]; elts := [* *];
    for s in NFIndependentSubsets(QX`pos, QX`rank) do
        if #s eq 0 then continue; end if;
        ux := NFUProduct(UX, s);
        inv := NFUInvariant(UX, ux);
        if useEps then
            inv := < inv[1], inv[2], inv[3], inv[4], NFUEpsilon(OwnForm[type], ux[1] - UX`IV) >;
        end if;
        ug := NFUProduct(URef`U, [ gidx[i] : i in s ]);
        k := 0;
        for j in [1..#owninv] do if owninv[j] eq inv then k := j; break; end if; end for;
        if k eq 0 then Append(~owninv, inv); Append(~elts, [* ug *]);
        else Append(~elts[k], ug); end if;
    end for;
    nat := [ "[" cat NFJordanString(inv[1]) cat "]" : inv in owninv ];
    if useEps then
        nat := [ nat[j] cat "{eps " cat NFChiString(owninv[j][5]) cat "}" : j in [1..#owninv] ];
    end if;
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

for name in ["G2","F4"] do
    Q := NFQSetup(name);
    UQ := NFUQSetup(Q);
    primes := name eq "G2" select [2,3,5,7,11,13] else [2,3,5,7,11,13,17,19];
    for p in primes do
        URef := NFUReference(Q, UQ, p);
        Ref := NFReference(Q, p);
        // agreement of the unipotent and nilpotent Jordan blocks label by label
        dV := []; dA := [];
        for i in [2..#URef`labels] do
            j := Index(Ref`labels, URef`labels[i]);
            if URef`invs[i][1] ne Ref`invs[j][1] then Append(~dV, URef`labels[i]); end if;
            if URef`invs[i][2] ne Ref`invs[j][2] then Append(~dA, URef`labels[i]); end if;
        end for;
        printf "UREF %o p=%o: %o classes named, merged %o, order-free %o; blocks differ from nilpotent on V_min for %o, on Lie(G) for %o\n",
            name, p, #URef`labels, URef`merged, URef`orderfree, dV, dA;
        if p le 3 then
            // all products over independent sets of positive roots: how many invariant classes?
            seen := {@ @}; unnamed := 0;
            for s in NFIndependentSubsets(Q`pos, Q`rank) do
                lab, inv := NFURecognise(URef, NFUProduct(URef`U, s));
                if lab eq "?" then
                    if inv notin seen then Include(~seen, inv); unnamed +:= 1; end if;
                end if;
            end for;
            printf "UREF %o p=%o: invariant classes of products of root elements not named: %o\n", name, p, unnamed;
        end if;
        for X in NFMaxRank[name] do
            if not X[2](p) then continue; end if;
            factors := [* UFactorClasses(URef, f[2], f[3]) : f in X[3] *];
            nf := #factors;
            for c in CartesianProduct([ {@ x : x in [0..#f] @} : f in factors ]) do
                cc := [ c[i] : i in [1..nf] ];
                if forall{ x : x in cc | x eq 0 } then continue; end if;
                u := <URef`U`IV, URef`U`IA>; lab := [];
                for i in [1..nf] do
                    if cc[i] eq 0 then Append(~lab, "0");
                    else
                        w := factors[i][cc[i]][2];
                        u := <u[1]*w[1], u[2]*w[2]>;
                        Append(~lab, factors[i][cc[i]][1]);
                    end if;
                end for;
                printf "ROW %o %o p=%o | %o | %o\n", name, X[1], p, lab, NFURecognise(URef, u);
            end for;
        end for;
    end for;
end for;

// ---- the maximal G2 < F4, p = 7 -------------------------------------------
// Root elements from run-nonmaxrank.m: e_a = e_0010 + e_0001 + e_1000,
// e_b = e_0110 + 4 e_1100.  The root groups of G2 act as exp(t rho(e)) since
// e_a lies in an A1 x tA2 Levi subalgebra and e_b is a sum of commuting root
// elements, and p = 7 exceeds every nilpotency index involved.
Q := NFQSetup("F4"); UQ := NFUQSetup(Q); p := 7;
URef := NFUReference(Q, UQ, p); S := URef`U`S; L := S`L; F := S`F;
Ea := NFSum(S, ["0010","0001","1000"]);
Eb := NFRoot(S, "0110") + (F!4)*NFRoot(S, "1100");
E31 := Ea*(Ea*(Ea*Eb));
expo := function(M)
    assert M^7 eq 0;
    E := M^0; P := M^0;
    for k in [1..6] do P := P*M/(F!k); E +:= P; end for;
    return E;
end function;
ug := func< e | < expo(NFVMatrix(S, e)), expo(NFAdMatrix(L, e)) > >;
mul := func< x, y | < x[1]*y[1], x[2]*y[2] > >;
xa := ug(Ea); xb := ug(Eb); x31 := ug(E31);
// consistency with the root elements of F4: exp(e_1000) is x_1000(1)
assert ug(NFRoot(S, "1000")) eq NFUProduct(URef`U, [ NFRootIndex(Q, "1000") ]);
for t in [* <"G2", mul(xa, xb)>, <"G2(a1)", mul(xb, x31)>, <"tA1", xa>, <"A1", xb> *] do
    lab, inv := NFURecognise(URef, t[2]);
    printf "ROW F4 G2 p=7 | [ %o ] | %o\n", t[1], lab;
    printf "G2max unipotent %o: V26 blocks %o, Lie(F4) blocks %o\n", t[1], NFJordanString(inv[1]), NFJordanString(inv[2]);
end for;
quit;
