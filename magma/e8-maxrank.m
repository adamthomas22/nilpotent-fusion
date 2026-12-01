// e8-maxrank.m : nilpotent (ROW) and unipotent (UROW) fusion for the
// maximal-rank reductive maximal connected subgroups of E8:
//   1 A8, 2 A4A4, 3 A2E6, 4 A1E7, 5 D8.
// Cases from NF_CASES, primes from NF_PRIMES (comma separated).
// For D8 in characteristic 2 a line CROW gives, for each unipotent class of
// D8, the E8-class of the product over a set of roots, labelled by the
// nilpotent D8-class of the sum over the same roots.
load "core.m";
load "data.m";
load "data-e8.m";
load "reference.m";
load "hesselink.m";
load "subgroups.m";
load "unipotent.m";
load "ufactor.m";
load "dtype.m";
load "dtype8.m";

which := [ StringToInteger(x) : x in Split(GetEnv("NF_CASES"), ",") ];
primes := [ StringToInteger(x) : x in Split(GetEnv("NF_PRIMES"), ",") ];
t0 := Cputime();
Q := NFQSetup("E8"); UQ := NFUQSetup(Q);

// <name, factors <own type, base in E8 (Bourbaki order of the type)>>
Xs := [*
    <"A8",    [* <"A8", ["13354321","10000000","00100000","00010000","00001000","00000100","00000010","00000001"]> *]>,
    <"A4.A4", [* <"A4", ["10000000","00100000","00010000","01000000"]>, <"A4", ["23465321","00000100","00000010","00000001"]> *]>,
    <"A2.E6", [* <"A2", ["00000001","23465431"]>, <"E6", ["10000000","01000000","00100000","00010000","00001000","00000100"]> *]>,
    <"A1.E7", [* <"A1", ["23465432"]>, <"E7", ["10000000","01000000","00100000","00010000","00001000","00000100","00000010"]> *]>,
    <"D8",    [* <"D8", ["22343210","00000001","00000010","00000100","00001000","00010000","01000000","00100000"]> *]>
*];
OwnQ := AssociativeArray(); OwnUQ := AssociativeArray();
for ic in which do for f in Xs[ic][2] do
    if not IsDefined(OwnQ, f[1]) then
        OwnQ[f[1]] := NFQSetup(f[1]);
        if f[1][1] in ["E","D"] then OwnUQ[f[1]] := NFUQSetup(OwnQ[f[1]]); end if;
    end if;
end for; end for;
printf "setup %o s\n", Cputime(t0);

DD := 0;
if 5 in which then
    t0 := Cputime();
    QD := OwnQ["D8"];
    b := [ [ StringToInteger(a[k]) : k in [1..8] ] : a in Xs[5][2][1][2] ];
    sub8 := { [ &+[ g[i]*b[i][j] : i in [1..8] ] : j in [1..8] ] : g in QD`roots };
    assert #sub8 eq 112 and sub8 subset Seqset(Q`roots);
    pair := func< v, w | &+[ v[k]*w[j]*Q`cartan[k][j] : k in [1..8], j in [1..8] ] >;     // <v, w^vee>
    wts := { [ pair(v, bb) : bb in b ] : v in Q`roots | v notin sub8 };
    has7 := [0,0,0,0,0,0,1,0] in wts; has8 := [0,0,0,0,0,0,0,1] in wts;
    assert has7 ne has8;
    hwE := has7 select [0,0,0,0,0,0,1,0] else [0,0,0,0,0,0,0,1];
    // which A7 = <b1..b6, b7 or b8> is a Levi subsystem of E8
    cnt := [];
    for last in [7,8] do
        bs := [ b[i] : i in [1..6] ] cat [ b[last] ];
        Append(~cnt, #[ v : v in Q`roots | Rank(Matrix(QQ, bs cat [ v ])) eq 7 ]);
    end for;
    assert Sort(cnt) eq [56, 126];
    // the classes marked ' meet the A7 that lies in a Levi subsystem E7 of E8, as in
    // Lawther, J. Algebra 322 (2009), Table 22: (A7)' lies in E6(a1)
    prime1 := cnt[1] eq 56 select 8 else 7;
    JD := NFInvariantForm(QD);
    DD := NFDSetup(QD, OwnUQ["D8"], JD, prime1);
    printf "D8: the half-spin module in Lie(E8) has highest weight %o; the A7 containing alpha_%o of D8 spans E7 and its classes are marked ', the other is a Levi subsystem of E8; nilpotent classes expected in odd characteristic: %o (%o s)\n",
        hwE, prime1, NFTypeDCount(8), Cputime(t0);
end if;

for p in primes do
    t0 := Cputime();
    Ref := NFReference(Q, p); S := Ref`S; L := S`L;
    URef := NFUReference(Q, UQ, p : Perms := 1); U := URef`U;
    T8 := [ L.(240+i) : i in [1..8] ];
    for ic in which do
        X := Xs[ic];
        t1 := Cputime();
        maps := [* NFSubsystemRootMap(S, OwnQ[f[1]], f[2]) : f in X[2] *];
        ok, d := NFCheckSubalgebra(S, maps, T8); assert ok;
        factors := [* *]; ufactors := [* *];
        for i in [1..#maps] do
            QX := OwnQ[X[2][i][1]];
            bb := [ [ StringToInteger(a[k]) : k in [1..#a] ] : a in X[2][i][2] ];
            gel := AssociativeArray();
            for g in QX`pos do
                v := [ &+[ g[k]*bb[k][j] : k in [1..QX`rank] ] : j in [1..8] ];
                gel[g] := NFUProduct(U, [ Q`idx[v] ]);
            end for;
            if QX`name eq "D8" then
                cls := NFD8Classes(S, DD, maps[i]);
                printf "D8 p=%o: %o nilpotent classes of D8\n", p, #cls;
                Append(~factors, cls);
                ucls := UD8Classes(URef, DD, gel, cls);
                printf "D8 p=%o: %o unipotent classes of D8\n", p, #ucls;
                Append(~ufactors, ucls);
            elif QX`name[1] eq "E" then
                Append(~factors, NFExceptionalClasses(S, QX, maps[i]));
                Append(~ufactors, UExceptional(U, QX, OwnUQ[QX`name], p, gel : Perms := 1));
            else
                Append(~factors, NFTypeAClasses(S, QX, maps[i]));
                unitv := func< j | [ (k eq j) select 1 else 0 : k in [1..QX`rank] ] >;
                Append(~ufactors, UTypeA(U, QX`rank, [ gel[unitv(j)] : j in [1..QX`rank] ]));
            end if;
        end for;
        for r in NFFusion(Ref, factors) do printf "ROW E8 %o p=%o | %o | %o\n", X[1], p, r[1], r[2]; end for;
        nf := #ufactors;
        for c in CartesianProduct([ {@ x : x in [0..#f] @} : f in ufactors ]) do
            cc := [ c[i] : i in [1..nf] ];
            if forall{ x : x in cc | x eq 0 } then continue; end if;
            u := <U`IV, U`IA>; lab := [];
            for i in [1..nf] do
                if cc[i] eq 0 then Append(~lab, "0");
                else u := mulU(u, ufactors[i][cc[i]][2]); Append(~lab, ufactors[i][cc[i]][1]); end if;
            end for;
            g := NFURecognise(URef, u);
            printf "UROW E8 %o p=%o | %o | %o\n", X[1], p, lab, g;
            if X[1] eq "D8" and p eq 2 then
                printf "CROW E8 %o p=%o | %o | %o\n", X[1], p, [ ufactors[1][cc[1]][3] ], g;
            end if;
        end for;
        printf "E8 %o p=%o done in %o s\n", X[1], p, Cputime(t1);
    end for;
    printf "E8 maximal rank p=%o done in %o s\n", p, Cputime(t0);
end for;
quit;
