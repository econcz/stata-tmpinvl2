* CERTIFICATION FILE for tmpinvl2 2.0.0
* (reference values computed with pytmpinv 5.0.0 at alpha = 1)
version 15.1
clear all
set more off

matrix br = (11.293473730885012 \ 11.86020619976148 \ 7.143808765659245 \  ///
    15.811195727382742)
matrix bc = (9.420714763578939 \ 8.705620004281265 \ 10.57778246198335 \  ///
    8.35812861626579 \ 9.046438577579138)
mata: st_matrix("M", I(20)[(1,7,14),.])
matrix bv = (2.8003818664186677 \ -0.1789387817377011 \ 1.8803052235305864)
matrix wr = (20.54644571490745 \ 15.995013676674768 \ 29.49055834258027 \  ///
    23.220457488987407 \ 22.161015035287402 \ 30.24605603111141 \  ///
    24.876516853453428 \ 17.7687714020979 \ 29.711884072227026)
matrix wc = (19.077679653525607 \ 26.43272531116465 \ 20.960901514312987 \  ///
    17.68028381251621 \ 21.707123041970657 \ 22.146058977340925 \  ///
    21.38102320811931 \ 21.371351861670348 \ 26.4003032873859 \  ///
    16.85926794932048)
mata: st_matrix("Mw", I(90)[(4,18,41,78),.])
matrix bw = (0.21971003980691683 \ 0.018671210260379767 \  ///
    3.0252812691492563 \ 1.8609263628260198)

* full_bounded
quietly tmpinvl2 full, brow(br) bcol(bc) model(M) bval(bv) lowerbound(0) ///
    upperbound(3)
matrix X_ref = ( ///
    2.8003818664186677, 3.0, 2.9726725057316283, 0.414818261128039, ///
    2.207000563529519 \ 3.0, 0.0, 3.0, 2.9616056656843295, 3.0 \  ///
    0.5189334312374316, 2.60422053835842, 1.5037104903288852, ///
    1.8803052235305844, 0.7380385481267749 \ 3.0, 3.0, 3.0, 3.0, 3.0)
assert mreldif(e(X), X_ref) < 1e-7
matrix R0 = J(4, 5, 0)
assert mreldif(e(replaced), R0) == 0
assert "`e(sweeps)'" == "."

* full_exact_diagonal
quietly tmpinvl2 full, brow(br) bcol(bc) exactdiagonal lowerbound(0)
matrix X_ref = ( ///
    0.0, 2.8655505273389985, 3.117573472494093, 3.0983708887534815, ///
    2.2119788422984477 \  ///
    3.1636186378522613, 0.0, 3.2071282586151595, 3.18792567487455, ///
    2.301533628419516 \  ///
    2.047525015615474, 1.839011691223278, 0.0, 2.071832052637762, ///
    1.1854400061827277 \  ///
    4.2095711101112006, 4.001057785719004, 4.253080730874098, 0.0, ///
    3.3474861006784553)
assert mreldif(e(X), X_ref) < 1e-7
matrix R0 = J(4, 5, 0)
assert mreldif(e(replaced), R0) == 0
assert "`e(sweeps)'" == "."

* reduced
quietly tmpinvl2 4 4, brow(wr) bcol(wc) model(Mw) bval(bw) lowerbound(0)
matrix X_ref = ( ///
    1.7780737751902156, 2.95110144451277, 2.3431210226403585, ///
    0.21971003980691653, 2.345650814870961, 2.394421474356545, ///
    1.8779951750029638, 2.6959275839773995, 2.435692961588136, ///
    1.5047514435720117 \  ///
    1.3749353373174475, 2.5479630066400025, 1.9399825847675902, ///
    1.9168966868837876, 1.5250661709275086, 1.5738368304130925, ///
    1.7451779218709529, 0.01867121026037934, 2.3028757084561264, ///
    1.0496082397487065 \  ///
    2.1986693810709017, 3.3716970503934567, 2.7637166285210446, ///
    3.2664511534743417, 2.874620637518064, 2.9233912970036484, ///
    2.7724064377702433, 3.590338846744681, 3.3301042243554173, ///
    2.399162706339301 \  ///
    1.802527075427303, 2.928303216237188, 2.32032279436479, ///
    1.9071481566579493, 2.3545747377084387, 2.403345397194028, ///
    2.3683700547942137, 2.367295460744322, 2.9260678413794, ///
    1.8425027581074387 \  ///
    3.0252812691492568, 2.1580097513211838, 1.5500293294487868, ///
    1.801203911287961, 2.248630492338451, 2.29740115182404, ///
    2.2624258094242116, 2.2613512153743205, 2.8201235960093975, ///
    1.7365585127374552 \  ///
    2.5050869296397087, 3.6308630704495948, 3.0228826485771974, ///
    2.6097080108703414, 3.0571345919208306, 3.1059052514064205, ///
    3.0709299090066122, 3.0698553149567207, 3.6286276955917978, ///
    2.545062612319849 \  ///
    2.216494360225602, 3.033721655518828, 2.4257412336464177, ///
    2.062134562636117, 2.5095611436866134, 2.5583318031721953, ///
    2.499078280145498, 2.511724575741731, 3.056776066730668, ///
    2.0029531679259382 \  ///
    1.476580444586032, 2.2938077398792585, 1.685827318006847, ///
    1.3513600175005662, 1.7987865985510625, 1.8475572580366437, ///
    1.8020246246560718, 1.8609263628260195, 2.359722411241243, ///
    1.2921786227903345 \  ///
    2.70003108210296, 3.5172583773961867, 2.909277955523775, ///
    2.5456712845134786, 2.9930978655639753, 3.0418685250495563, ///
    2.9826150020228686, 2.995261297619102, 3.5403127886080386, ///
    2.4864898898032637)
assert mreldif(e(X), X_ref) < 1e-7
matrix R0 = J(9, 10, 0)
assert mreldif(e(replaced), R0) == 0
assert "`e(sweeps)'" == "10"

* sample (if selects the rows)
clear
quietly set obs 3
generate double b4 = cond(_n <= 2, 1, 100)
quietly tmpinvl2 full if _n <= 2, brow(b4) bcol(b4)
matrix X_ref = J(2, 2, 0.5)
assert e(N) == 2 & mreldif(e(X), X_ref) < 1e-12
clear

* reduced_sample (no known cells; e(sample) kept through the block reload)
quietly set obs 4
generate double t5 = 1
quietly tmpinvl2 3 3, brow(t5) bcol(t5)
matrix X_ref = J(4, 4, 0.25)
assert mreldif(e(X), X_ref) < 1e-10
matrix M5 = I(16)
matrix v5 = J(16, 1, 0.25)
quietly tmpinvl2 3 3, brow(t5) bcol(t5) model(M5) bval(v5)
quietly count if e(sample)
assert e(N) == 4 & r(N) == 4 & mreldif(e(X), X_ref) < 1e-10
quietly tmpinvl2, reduced(2)
quietly count if e(sample)
assert r(N) == 4

* reduced_store (a later fit keeps the blocks of a stored one; an overwritten
* saving() file stops the replay)
estimates store first
quietly replace t5 = 2
quietly tmpinvl2 3 3, brow(t5) bcol(t5)
estimates restore first
quietly tmpinvl2, reduced(1)
assert mreldif(e(X), X_ref) < 1e-10
quietly tmpinvl2 3 3, brow(t5) bcol(t5) saving(cert_same)
estimates store second
quietly tmpinvl2 3 3, brow(t5) bcol(t5) saving(cert_same)
estimates restore second
capture tmpinvl2, reduced(1)
assert _rc == 498 & "`e(model_i)'" == "4"
erase cert_same.ster

* saving_quotes (a quoted saving() with a space; a shortened file of the same
* fit stops the replay)
quietly tmpinvl2 3 3, brow(t5) bcol(t5) saving("cert quoted")
assert strpos(`"`e(cmdline)'"', `"saving("cert quoted")"') > 0
quietly tmpinvl2, reduced(2)
quietly estimates save "cert quoted", replace
capture tmpinvl2, reduced(1)
assert _rc == 498 & "`e(model_i)'" == "2"
erase "cert quoted.ster"
clear

* errors (an unknown option); ttest without M rows
matrix b5 = (2 \ 2)
capture tmpinvl2 full, brow(b5) bcol(b5) auditbogus
assert _rc == 198
quietly tmpinvl2 full, brow(b5) bcol(b5)
quietly estat ttest, samplesize(8) seed(42)
* 2.0.1: r() > 1 with more than one block is an error; the full model
* recovers the identity
matrix I4 = I(4)
matrix b14 = (1 \ 1 \ 1 \ 1)
matrix M14 = J(4, 16, 0)
forvalues k = 1/4 {
    matrix M14[`k', (`k' - 1) * 4 + `k'] = 1
}
capture tmpinvl2 3 3, brow(b14) bcol(b14) model(M14) bval(b14)  ///
    lowerbound(0) r(2)
assert _rc == 198
quietly tmpinvl2 full, brow(b14) bcol(b14) model(M14) bval(b14)  ///
    lowerbound(0) r(2)
assert mreldif(e(X), I4) < 1e-8

* 2.0.1: the sweeps do not depend on the units
matrix T4 = (7, 1, 4, 0 \ 1, 8, 2, 4 \ 0, 2, 9, 3 \ 3, 5, 1, 6)
local n = 0
foreach s in 1 1e-4 1e-9 1e6 {
    local ++n
    matrix brs = T4 * J(4, 1, 1) * `s'
    matrix bcs = (J(1, 4, 1) * T4)' * `s'
    matrix bvs = vecdiag(T4)' * `s'
    quietly tmpinvl2 3 3, brow(brs) bcol(bcs) model(M14) bval(bvs) lowerbound(0)
    matrix X`n' = e(X) / `s'
    local sw`n' = "`e(sweeps)'"
    assert mreldif(X`n', X1) < 1e-6
    assert "`sw`n''" == "`sw1'"
}

di as res _n "tmpinvl2: all certification checks passed"
