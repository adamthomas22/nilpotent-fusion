// e7-maxrank.m : nilpotent (ROW) and unipotent (UROW) fusion for the
// maximal-rank reductive maximal connected subgroups of E7: A7, A2A5, A1D6.
load "core.m";
load "data.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";
load "unipotent.m";
load "ufactor.m";
load "dtype.m";

Q := NFQSetup("E7"); UQ := NFUQSetup(Q);
OwnQ := AssociativeArray(); OwnUQ := AssociativeArray();
for t in ["A1","A2","A5","A7","D6"] do OwnQ[t] := NFQSetup(t); end for;
OwnUQ["D6"] := NFUQSetup(OwnQ["D6"]);
HS := NFModuleQ(OwnQ["D6"], [0,0,0,0,0,1]);
JD := NFInvariantForm(OwnQ["D6"]);
printf "D6: half-spin module of dimension %o; nilpotent classes expected in odd characteristic: %o\n", Nrows(HS[1]), NFTypeDCount(6);
primes := [2,3,5,7,11,13,17,19];

// <name, factors <display type, own type, base in E7>>
Xs := [*
    <"A7",    [* <"A7", ["1000000","0010000","0001000","0000100","0000010","0000001","1223210"]> *]>,
    <"A2.A5", [* <"A2", ["1000000","1234321"]>, <"A5", ["0100000","0001000","0000100","0000010","0000001"]> *]>,
    <"A1.D6", [* <"A1", ["2234321"]>, <"D6", ["0000001","0000010","0000100","0001000","0100000","0010000"]> *]>
*];

for p in primes do
    t0 := Cputime();
    Ref := NFReference(Q, p); S := Ref`S; L := S`L;
    URef := NFUReference(Q, UQ, p : Perms := 2); U := URef`U;
    dV := []; dA := [];
    for i in [2..#URef`labels] do
        j := Index(Ref`labels, URef`labels[i]);
        if URef`invs[i][1] ne Ref`invs[j][1] then Append(~dV, URef`labels[i]); end if;
        if URef`invs[i][2] ne Ref`invs[j][2] then Append(~dA, URef`labels[i]); end if;
    end for;
    printf "UREF E7 p=%o: %o classes named, merged %o, order-free on the sampled orderings %o; blocks differ from nilpotent on V_min for %o, on Lie(G) for %o\n",
        p, #URef`labels, URef`merged, URef`orderfree, dV, dA;
    T7 := [ L.(126+i) : i in [1..7] ];
    for X in Xs do
        maps := [* NFSubsystemRootMap(S, OwnQ[f[1]], f[2]) : f in X[2] *];
        ok, d := NFCheckSubalgebra(S, maps, T7); assert ok;
        factors := [* *]; ufactors := [* *];
        for i in [1..#maps] do
            QX := OwnQ[X[2][i][1]];
            // G-level root group elements of the factor
            b := [ [ StringToInteger(a[k]) : k in [1..#a] ] : a in X[2][i][2] ];
            gel := AssociativeArray();
            for g in QX`pos do
                v := [ &+[ g[k]*b[k][j] : k in [1..QX`rank] ] : j in [1..7] ];
                gel[g] := NFUProduct(U, [ Q`idx[v] ]);
            end for;
            if QX`name eq "D6" then
                cls := NFTypeDClasses(S, QX, maps[i], HS, JD);
                printf "A1.D6 p=%o: %o nilpotent classes of D6 found\n", p, #cls;
                Append(~factors, cls);
                ucls := UTypeD(URef, QX, OwnUQ["D6"], HS, JD, gel);
                printf "A1.D6 p=%o: %o unipotent classes of D6 found\n", p, #ucls;
                Append(~ufactors, ucls);
            else
                Append(~factors, NFTypeAClasses(S, QX, maps[i]));
                unitv := func< j | [ (k eq j) select 1 else 0 : k in [1..QX`rank] ] >;
                Append(~ufactors, UTypeA(U, QX`rank, [ gel[unitv(j)] : j in [1..QX`rank] ]));
            end if;
        end for;
        for r in NFFusion(Ref, factors) do printf "ROW E7 %o p=%o | %o | %o\n", X[1], p, r[1], r[2]; end for;
        // unipotent rows
        nf := #ufactors;
        for c in CartesianProduct([ {@ x : x in [0..#f] @} : f in ufactors ]) do
            cc := [ c[i] : i in [1..nf] ];
            if forall{ x : x in cc | x eq 0 } then continue; end if;
            u := <U`IV, U`IA>; lab := [];
            for i in [1..nf] do
                if cc[i] eq 0 then Append(~lab, "0");
                else u := mulU(u, ufactors[i][cc[i]][2]); Append(~lab, ufactors[i][cc[i]][1]); end if;
            end for;
            printf "UROW E7 %o p=%o | %o | %o\n", X[1], p, lab, NFURecognise(URef, u);
        end for;
    end for;
    printf "E7 maximal rank p=%o done in %o s\n", p, Cputime(t0);
end for;
quit;
