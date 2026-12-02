{smcl}
{* *! version 2.0.1  02dec2026}{...}
{viewerjumpto "Syntax" "tmpinvl2##syntax"}{...}
{viewerjumpto "Description" "tmpinvl2##description"}{...}
{viewerjumpto "Postestimation" "tmpinvl2##postestimation"}{...}
{viewerjumpto "Remarks" "tmpinvl2##remarks"}{...}
{viewerjumpto "Examples" "tmpinvl2##examples"}{...}
{viewerjumpto "Stored results" "tmpinvl2##results"}{...}
{viewerjumpto "Warnings and troubleshooting" "tmpinvl2##warnings"}{...}
{viewerjumpto "Limitations" "tmpinvl2##limitations"}{...}
{viewerjumpto "What's new" "tmpinvl2##whatsnew"}{...}

{title:Title}
{phang}
{cmd:tmpinvl2} {hline 2} Tabular Matrix Problems via Pseudoinverse Estimation (TMPinv), a two-step estimator
for underdetermined, ill-posed or structurally constrained allocation problems, based
on the L2 norm (i.e. the special case {it:α} = 1, in Mata)

{title:Requirements}

{phang}
{helpb clspl2}: Convex Least Squares Programming (CLSP) is a modular two-step
estimator for solving underdetermined, ill-posed, or structurally constrained
least-squares problems, based on the L2 norm (i.e. implementing the
{bf:alpha = 1} special case), version {bf:2.0.0} or later.

{marker syntax}{...}
{title:Syntax}

{p 8 17 2}
{cmdab:tmpinvl2}
{help strings:{it:string}}
{ifin}
[{cmd:,} {it:options}]

{synoptset 35 tabbed}{...}
{synopthdr}
{synoptline}

{syntab:Problem definition}
{synopt :{it:string}}One of: {bf:full}/{bf:general} - full model or {bf: # #} -
        reduced model with given matrix dimensions (rows columns), so that the
        problem is estimated by block-coordinate (Gauss-Seidel) sweeps over
        contiguous submatrices of the original table: each block is fitted
        with the other blocks fixed. For example, {bf:6 6} implies 5 × 5
        data blocks with 1 slack row and 1 slack column each (edge blocks may
        be smaller). The minimum is {bf:3 3}.{p_end}
{synopt :{opth red:uced(#)}}Position within the reduced model, from which the
        respective reduced solution's results are loaded into {cmd:e()}, with
        possible values ranging between {bf:-number of reduced problems}
        (equivalent to {bf:1}) and {bf:number of reduced problems} (equivalent
        to {bf:-1}) (default {bf:-1}). Requires reduced model.{p_end}

{syntab:Right-hand side}
{synopt :{opth brow:(strings:string)}}Right-hand side vector of row totals,
        {help varname:{it:varname}} or {it:name of an existing matrix}. Please
        note that both {bf:brow({help strings:{it:string}})} and
        {bf:bcol({help strings:{it:string}})} must be provided. Required.{p_end}
{synopt :{opth bcol:(strings:string)}}Right-hand side vector of column totals,
        {help varname:{it:varname}} or {it:name of an existing matrix}. Please
        note that both {bf:brow({help strings:{it:string}})} and
        {bf:bcol({help strings:{it:string}})} must be provided. Required.{p_end}
{synopt :{opth bval:(strings:string)}}Right-hand side vector of known cell
        values, {help varname:{it:varname}} or
        {it:name of an existing matrix}.{p_end}

{syntab:Left-hand side}
{synopt :{opth s:lackvars(strings:string)}}Block {bf:S}, of shape
        (m + p)×(m + p), of the design matrix {bf:A} = [{bf:C}, {bf:S}\ {bf:M},
        {bf:Q}], {help varlist:{it:varlist}} or
        {it:name of an existing matrix}. A diagonal sign slack (surplus) matrix
        with entries in {{bf:0},{bf:±1}}: {bf:0} enforces equality (==
        {bf:brow({help strings:{it:string}})} or
        {bf:bcol({help strings:{it:string}})}), {bf:1} enforces a
        lower-than-or-equal (≤) condition, {bf:-1} enforces a
        greater-than-or-equal (≥) condition. The first m diagonal entries
        correspond to row constraints, and the remaining p to column
        constraints. By default, the slacks are non-negative (see
        {bf:noslacksign}), so that a row is free on its feasible side and a
        least-squares row on its infeasible side. Please note that, in the
        reduced model, {bf:S} is ignored: slack behavior is derived implicitly
        from block-wise marginal totals.{p_end}
{synopt :{opth mod:el(strings:string)}}Block {bf:M} of the design matrix
        {bf:A} = [{bf:C}, {bf:S}\ {bf:M}, {bf:Q}], {help varlist:{it:varlist}}
        or {it:name of an existing matrix}. Each row defines a linear
        restriction on the flattened solution matrix. The corresponding
        right-hand side values must be provided in
        {bf:bval({help strings:{it:string}})}. This block is used to encode
        known cell values. Please note that, in the reduced model, {bf:M} must
        be a unique row subset of an identity matrix (i.e.
        diagonal-only). Arbitrary or non-diagonal model matrices cannot be
        mapped to reduced blocks, making the model infeasible.{p_end}
{synopt :{opth i:(#)}}Grouping size for row    sum constraints in
        APs/TMs.{p_end}
{synopt :{opth j:(#)}}Grouping size for column sum constraints in
        APs/TMs.{p_end}
{synopt :{opt zerod:iagonal}}Add soft model rows {it:x}ₖₖ = 0 for the diagonal of
        {bf:X} in APs/TMs (fitted in the least-squares sense). Mutually
        exclusive with {bf:exactdiagonal}.{p_end}
{synopt :{opt exact:diagonal}}Enforce exact zeros on the diagonal of {bf:X} by
        setting the bounds of the diagonal cells to (0, 0); the bounds must
        admit 0 on the diagonal. Mutually exclusive with
        {bf:zerodiagonal}.{p_end}
{synopt :{opt sym:metric}}Enforce symmetry of the estimated solution matrix
        as: {bf:e(X)} = {bf:0.5} * ({bf:e(X)} + {bf:e(X)}'). Applies to
        {bf:e(X)} only (after the sweeps in the reduced model). For proper
        model symmetry, please add explicit symmetry constraints to {bf:M} in a
        full-model solve instead of using this option.{p_end}

{syntab:Prior information}
{synopt :{opth lower:bound(numlist)}}Lower bounds on cell values. If a single
        value is given, it is applied to all m×p cells; otherwise, one value
        per cell (row by row) is expected. A missing value ({bf:.} or
        {bf:.a-z}) denotes an unbounded side ({bf:-∞}). The bounds are
        enforced exactly by CLSP (block-wise in the reduced model).{p_end}
{synopt :{opth upper:bound(numlist)}}Upper bounds on cell values, specified as
        in {bf:lowerbound()} (a missing value denotes {bf:∞}).{p_end}
{synopt :{opth replace:value(numlist)}}Replacement value (real or missing
        {bf:.} or {bf:.a-z}) for the cells of a full or block model whose
        bounded first step did not converge and for the cells that violate
        their bounds by more than {bf:tolerance({help real:{it:real}})} after
        symmetrization (default {bf:.}). The replaced cells are marked in
        {cmd:e(replaced)}. Mutually exclusive with {bf:keepestimates}.{p_end}
{synopt :{opt keep:estimates}}Do not replace any cell; {cmd:e(replaced)} is a
        zero matrix.{p_end}
{synopt :{opt noslacks:ign}}Do not require the slacks of {bf:S} to be
        non-negative (by default, they are if {bf:S} is supplied). Ignored in
        the reduced model.{p_end}
{synopt :{opt scale}}Equilibrate the columns of {bf:A}{bf:Z} (unit L2 norms)
        and solve both steps in the scaled variables.{p_end}
{synopt :{opth sweep:limit(#)}}Maximum number of block sweeps in the reduced
        model (default {bf:100}). The sweeps stop when the largest change of a
        cell is below {bf:tolerance({help real:{it:real}})} times max|{bf:X}|
        ({bf:tolerance()} for a zero table); otherwise, a note is displayed.{p_end}

{syntab:Estimation (first step)}
{synopt :{opth r:(#)}}Number of refinement iterations for the
        pseudoinverse-based estimator {bf:ẑ} (default {bf:1}). In the reduced
        model with more than one block, only {bf:r(1)} is supported.{p_end}
{synopt :{opth z:(name)}}A symmetric idempotent matrix (projector) defining
        the subspace for Bott-Duffin pseudoinversion. By default, the identity
        matrix is used, reducing the Bott-Duffin inverse to the Moore-Penrose
        case.{p_end}
{synopt :{opth rcond:(real)}}Relative cutoff on the singular values of
        {bf:A}{bf:Z}: the singular values {it:σ} ≤ {cmd:rcond()}·{it:σ}ₘₐₓ are set to zero in
        {bf:A}ₖ, which is used in Step 1, for the right-hand side {bf:w}* of
        Step 2, and in Step 2. If {bf:0}, the default cutoff
        √(max(rows, columns)·{it:ε}) is applied; if {bf:-1}, the cutoff equals
        {bf:tolerance({help real:{it:real}})}; a number in (0, 1)
        is the cutoff itself (default {bf:0}).{p_end}
{synopt :{opth tol:erance(real)}}Tolerance of the estimator: convergence of the
        NRMSE between refinement iterations, the bounded least squares of
        Step 1, the verification of Step 2, the bound check of
        {bf:replacevalue()}, and the sweeps of the reduced model. If {bf:-1},
        the {it:square root of machine epsilon} is applied; otherwise, a
        number in (0, 1) (default {bf:-1}).{p_end}
{synopt :{opth iter:ationlimit(#)}}Maximum number of iterations allowed in the
        refinement loop and of active-set passes in the bounded Step 1. If
        {bf:0}, the default of {bf:50} is applied (default {bf:0}).{p_end}

{syntab:Estimation (second step)}
{synopt :{opt nofinal}}Suppress the second step, which refines {bf:ẑ} at
        {it:α} = 1: {bf:z}* is the point closest to the unbounded
        estimate {bf:ẑ}₀ = {bf:A}ₖ⁺{bf:b} (in the L2 norm) subject to
        {bf:A}ₖ{bf:z} = {bf:w}* = {bf:A}ₖ{bf:ẑ}, the bounds, and the
        slack signs, computed exactly in Mata by {helpb clspl2}. The solution
        is verified; if the verification fails, {bf:z} = {bf:ẑ} is returned
        with a note.{p_end}

{syntab:Other}
{synopt :{opth condtol:erance(real)}}Singular-value cutoff for the custom
        condition number function. If set to a {bf:missing value}, the
        implementation uses an internal relative cutoff of {bf:1e-14}.{p_end}
{synopt :{opth sa:ving(strings:string)}}path for the reduced-model {cmd:.ster}
        file, from which a block is loaded on replay and by {cmd:estat}; by
        default, each estimation saves its own file in {cmd:c(tmpdir)}. If
        the file was overwritten by another estimation, replay stops with an
        error.{p_end}

{synoptline}
{p2colreset}{...}
{p 4 6 2}
{help varname} and {help varlist} in {bf:brow({help strings:{it:string}})},
{bf:bcol({help strings:{it:string}})}, {bf:bval({help strings:{it:string}})},
{bf:slackvars({help strings:{it:string}})}, and
{bf:model({help strings:{it:string}})} may not contain time-series operators
or factor variables and are filtered by {ifin} with missing values being
excluded by default; see {help tsvarlist} and {help fvvarlist}.{p_end}
{p 4 6 2}
{opt by}, {opt collect}, {opt fp}, {opt rolling}, {opt statsby}, and {cmd:xi}
are allowed; see {help prefix}.{p_end}
{marker weight}{...}
{p 4 6 2}
{cmd:weight}s are not allowed; see {help weight}.
{p_end}
{p 4 6 2}
See {ul:{bf:Postestimation}} for features available after estimation.{p_end}

{marker description}{...}
{title:Description}

{pstd}
{cmd:tmpinvl2} implements {bf:Tabular Matrix Problems via Pseudoinverse Estimation (TMPinv)}, an
application of the Convex Least Squares Programming (CLSP) estimator (Bolotov 2025) to allocation
problems (AP), or tabular matrix problems (TM) for flow variables, such as transaction matrices and
input-output tables: a matrix {bf:X} ∈ ℝᵐˣᵖ is estimated from its known row and column sums, known
cells and bounds on the cells. {cmd:tmpinvl2} is the special case {it:α} = 1 of {helpb tmpinv},
implemented in Mata without a convex-programming solver; the estimation follows the CLSP 5.0
methodology and uses the Mata engine of {helpb clspl2}.

{pstd}
{bf:Canonical form.} A problem is written as one linear system

{p 8 8 2}
{bf:A}{bf:z} = {bf:b},{space 4}{bf:A} = [{bf:C}, {bf:S}, {bf:0} \ {bf:M},
{bf:0}, {bf:Q}],{space 4}{bf:z} = ({bf:x}ᵀ, {bf:y}ᵀ, {bf:y}ᵣᵀ)ᵀ,{p_end}

{pstd}
where {bf:x} ∈ ℝⁿ are the unknowns of interest (the cells of {bf:X} stored row
by row, {it:n} = {it:mp}); {bf:C} ({it:k} × {it:n}) are the
constraint rows, such as known totals or linear restrictions on {bf:x}; {bf:S}
({it:k} × {it:s}) holds
the coefficients of the slack variables {bf:y} of the constraint rows ({it:S}ᵢᵢ
= +1 for a "≤" row and
{it:S}ᵢᵢ = −1 for a "≥" row); {bf:M} ({it:l} × {it:n}) are the model rows, such
as a regression design
matrix or the selection of known cells; and {bf:Q} ({it:l} × {it:l}) holds the coefficients of the
residual slacks {bf:y}ᵣ of the model rows (it has no columns unless {cmd:r()} > 1). The right-hand
side {bf:b} stacks the right-hand sides of the constraint rows and of the model rows. All rows of
{bf:A}, the constraint rows included, are fitted in the least-squares sense: in
an inconsistent system,
the fit of the constraint rows is traded off against that of the model rows. Only the bounds on
{bf:x} and the signs of the slacks are enforced exactly.

{pstd}
{bf:Canonical form of TMPinv.} The unknowns are the cells of {bf:X} stored row by row,
{bf:x} = vec({bf:X}ᵀ). The constraint rows are the row and column sums; for {it:i} = {it:j} = 1,

{p 8 8 2}
{bf:C} = [{bf:I}ₘ ⊗ {bf:1}ₚᵀ \ {bf:1}ₘᵀ ⊗ {bf:I}ₚ],{p_end}

{pstd}
and grouped totals ({it:i}, {it:j} > 1) sum {it:i} consecutive rows or {it:j} consecutive columns.
The right-hand side {bf:b} stacks the row totals ({cmd:brow()}), the column
totals ({cmd:bcol()}) and
the known values ({cmd:bval()}), which belong to the model rows {bf:M}
({cmd:model()}) that select the
known cells. The option
{cmd:zerodiagonal} adds the soft model rows {it:x}ₖₖ = 0, whereas {cmd:exactdiagonal} fixes the
diagonal cells at zero by bounds. Signed slacks ({cmd:slackvars()}) turn totals into inequalities on
their feasible side.

{pstd}
{bf:Reduced model.} For large tables, the table can be split into contiguous
blocks, whose dimensions are
given instead of {bf:full} (e.g. {bf:6 6} for blocks of 5 × 5 cells with one slack row and one slack
column each), which are fitted by block-coordinate (Gauss-Seidel) sweeps:
in each sweep, every block is fitted to the row and column totals net of the other blocks, with its
known cells and bounds, starting from the minimum-norm table. The sweeps stop
when the largest change
of a cell is below {cmd:tolerance()} ({cmd:e(sweeps)} reports their number).

{pstd}
{bf:Symmetric tables.} With {cmd:symmetric}, the estimate is averaged with its
transpose after the fit,
({bf:X} + {bf:X}ᵀ)/2; cells that then violate a bound are set to
{cmd:replacevalue()} and are reported
in {cmd:e(replaced)}.

{pstd}
{bf:Step 1: pseudoinverse estimate.} Let {bf:A}ₖ = {bf:U}ₖ{bf:Σ}ₖ{bf:V}ₖᵀ denote {bf:A}{bf:Z} with
the singular values {it:σ} ≤ {it:c}·{it:σ}ₘₐₓ set to zero, where {bf:Z} is a symmetric idempotent
matrix (a projector; by default, {bf:Z} = {bf:I}) and {it:c} is the relative cutoff of {cmd:rcond()}
(by default, √(max(rows, columns)·{it:ε}) with the machine epsilon {it:ε}). The
unbounded estimate is

{p 8 8 2}
{bf:ẑ}₀ = {bf:A}ₖ⁺{bf:b},{p_end}

{pstd}
i.e. the minimum-norm least-squares solution of {bf:A}ₖ{bf:z} = {bf:b}, which is the Moore-Penrose
solution of {bf:A}{bf:z} = {bf:b} when {bf:Z} = {bf:I} and no singular value is discarded. For
{bf:Z} ≠ {bf:I}, it equals the Bott-Duffin solution ({bf:Z}{bf:A}ᵀ{bf:A}{bf:Z})⁺{bf:Z}{bf:A}ᵀ{bf:b}
(with the cutoff squared on its eigenvalues), which restricts the estimate to the range of {bf:Z}, but it is computed
without squaring the condition number of {bf:A}{bf:Z}. The cutoff applies to all steps, and a
discarded singular value is treated as an exact zero; the effective rank is stored in {cmd:e(rank)}.
With bounds on {bf:x} or signed slacks, Step 1 solves the bounded least-squares problem

{p 8 8 2}
{bf:ẑ} ∈ argmin ‖{bf:b} − {bf:A}ₖ{bf:z}‖₂{space 3}subject to{space 3}{bf:l} ≤ {bf:z} ≤ {bf:u}{p_end}

{pstd}
by bounded-variable least squares (the Lawson-Hanson active-set method in the bounded form of Stark
and Parker), whose iterates are always feasible, and verifies the result by the Karush-Kuhn-Tucker
(KKT) conditions (if the active-set method reaches {cmd:iterationlimit()}
passes, it is continued until it converges). The estimate {bf:ẑ} satisfies the
bounds exactly; without bounds,
{bf:ẑ} = {bf:ẑ}₀. If {cmd:r()} > 1, Step 1 is repeated with {bf:Q} = diag(−sign({bf:e})), where
{bf:e} are the residuals of the model rows, until the NRMSE changes by less
than {cmd:tolerance()}; the misfit of the model rows is thus moved into {bf:y}ᵣ, and the constraint
rows can be met exactly at the cost of a Ridge-type compromise in {bf:x}.

{pstd}
{bf:Step 2: L2 correction.} The fitted vector {bf:w}* = {bf:A}ₖ{bf:ẑ} is unique, and
{it:ρ} = ‖{bf:b} − {bf:w}*‖₂ ({cmd:e(rho)}) is the smallest residual norm within
the numerical range of
{bf:A} under the bounds. Unless {cmd:nofinal} is specified, Step 2 selects among all solutions that
attain this fit the one closest to the unbounded estimate {bf:ẑ}₀ in the L2 norm:

{p 8 8 2}
{bf:z}* = argmin ‖{bf:z} − {bf:ẑ}₀‖₂²{space 3}subject to{space 3}{bf:A}ₖ{bf:z} =
{bf:w}*, {bf:l} ≤ {bf:z} ≤ {bf:u},{p_end}

{pstd}
i.e. the special case {it:α} = 1 of {helpb tmpinv}. The solution is unique and,
for {bf:Z} = {bf:I}, it
is the minimum-norm (bounded) least-squares solution. Without active bounds or signed slacks, it is
computed in closed form; otherwise, the exact minimizer is computed by a dual
semismooth Newton method.
The solution is verified (bounds, the equality rows, and an objective not larger than that of
{bf:ẑ}); if the verification fails, {bf:z}* = {bf:ẑ} is returned with a note.

{pstd}
{bf:Numerical stability.} The condition numbers {it:κ}(·) = {it:σ}ₘₐₓ/{it:σ}ₘᵢₙ
are computed over the
singular values {it:σ} > {cmd:condtolerance()}·{it:σ}ₘₐₓ, which keeps the
results reproducible across
platforms: {cmd:e(kappaC)} = {it:κ}([{bf:C}, {bf:S}, {bf:0}]) of the constraint rows of {bf:A},
{cmd:e(kappaB)} = {it:κ}({bf:B}) with {bf:B} = {bf:A}[{bf:C}, {bf:S}, {bf:0}]⁺, and
{cmd:e(kappaA)} = {it:κ}({bf:A}). The angular alignment of the {it:k} constraint rows {bf:c}ᵢ is
measured by the root mean square alignment

{p 8 8 2}
RMSA = √(2/({it:k}({it:k} − 1))·∑ cos²({bf:c}ᵢ, {bf:c}ⱼ)),{space 3}RMSAᵢ =
√(1/({it:k} − 1)·∑ cos²({bf:c}ᵢ, {bf:c}ⱼ)),{p_end}

{pstd}
where the first sum runs over all pairs {it:i} < {it:j} and the second over all
{it:j} ≠ {it:i}. RMSA
lies in [0, 1]: values close to 1 indicate near-collinear rows and potential ill-conditioning,
values close to 0 near-orthogonal rows. {cmd:estat corr} deletes each constraint row in turn, refits
the model, and reports the RMSAᵢ together with the changes of the condition
numbers, of the NRMSE and
of the norms of {bf:ẑ}, {bf:z} and {bf:x} (a correlogram of the constraint rows).

{pstd}
{bf:Goodness of fit.} The statistics remain defined for underdetermined
problems. The normalized root
mean square error is NRMSE = ‖{bf:b} − {bf:A}{bf:z}‖₂ / (√{it:N}·sd({bf:b})), where {it:N} is the
number of rows of {bf:A} and sd(·) is the population standard deviation; the partial NRMSE and the
partial R² use the residuals of the model rows only (R² = 1 − ‖{bf:e}‖₂²/TSS, where TSS is the total
sum of squares of their right-hand side).
{cmd:estat ttest} tests H₀: the mean of a sample of NRMSE values equals the
observed NRMSE, where the
sample is obtained by resampling the fitted residuals with replacement (bootstrap, the default; the
null mean is then close to the observed NRMSE by construction, so that the test
checks the resampling
variability rather than the fit) or by re-estimating the model with a right-hand side of pure noise
({cmd:simulate}; Monte Carlo). The p-values are descriptive: the denominator of {it:t} is the
Monte Carlo standard error of the sample mean, which shrinks with {bf:samplesize()}, so that a
larger sample makes any nonzero difference significant. The sensitivity bands {bf:z} ∓ |{bf:z}|·{it:κ}({bf:A})·‖{bf:b} −
{bf:A}{bf:z}‖₂/‖{bf:b}‖₂ (and the corresponding parts for {bf:x} and {bf:y}) are a heuristic,
condition-weighted measure of sensitivity derived from the perturbation bound of
the condition number;
they imply no statistical coverage.

{marker postestimation}{...}
{title:Postestimation}

{pstd}
For total RMSA and sensitivity of [{bf:C}, {bf:S}] to dropping one row:
{break}
{cmdab:. tmpinvl2 estat corr}
[{cmd:,} {it:options}]

{synoptset 35 tabbed}{...}
{synopthdr}
{synoptline}

{synopt :{opth red:uced(#)}}Position within the reduced model, from which the
        respective reduced solution's results are loaded into {cmd:e()}, with
        possible values ranging between {bf:-number of reduced problems}
        (equivalent to {bf:1}) and {bf:number of reduced problems} (equivalent
        to {bf:-1}) (default {bf:e(model_i)}).{p_end}
{synopt :{opt reset:}}Force recomputation of all diagnostic values instead of
        replaying previously stored results.{p_end}
{synopt :{opth thresh:old(real)}}If positive, limits the output to constraints
        with {bf:e(rmsa_i)} ≥ {bf:threshold({help real:{it:real}})}.{p_end}
{synopt :{opt bar}}Display a vertical bar chart for {bf:e(rmsa_i)} or for the
        stored result named in {bf:matrix({help strings:{it:string}})}. If the
        stored result is a matrix, a panel of bar charts is produced, with the
        number of columns controlled by {bf:ncols({help #:{it:#}})}. Mutually
        exclusive with {bf:hbar}.{p_end}
{synopt :{opt hbar}}Display a horizontal bar chart for {bf:e(rmsa_i)} or for
        the stored result named in {bf:matrix({help strings:{it:string}})}. If
        the stored result is a matrix, a panel of horizontal bar charts is
        produced, with the number of columns controlled by
        {bf:ncols({help #:{it:#}})}. Mutually exclusive with {bf:bar}.{p_end}
{synopt :{opth mat:rix(string)}}Stored result in e() to graph
        (default {bf:rmsa_i}). Requires {bf:bar} or {bf:hbar}.{p_end}
{synopt :{opth ncol:s(#)}}Number of columns in the graph panel when plotting
        a matrix (default {bf:1}). Requires {bf:bar} or {bf:hbar}.{p_end}

{synoptline}
{p2colreset}{...}

{pstd}
For the bootstrap or Monte Carlo t-test for the mean of the NRMSE:
{break}
{cmdab:. tmpinvl2 estat ttest}
[{cmd:,} {it:options}]

{synoptset 35 tabbed}{...}
{synopthdr}
{synoptline}

{synopt :{opth red:uced(#)}}Position within the reduced model, from which the
        respective reduced solution's results are loaded into {cmd:e()}, with
        possible values ranging between {bf:-number of reduced problems}
        (equivalent to {bf:1}) and {bf:number of reduced problems} (equivalent
        to {bf:-1}) (default {bf:e(model_i)}).{p_end}
{synopt :{opt reset:}}Force a new generation of the t-test sample instead of
        replaying previously stored results.{p_end}
{synopt :{opth sample:size(#)}}Size of the sample of NRMSE values under
        H₀ (default {bf:50}).{p_end}
{synopt :{opth seed:(#)}}Optional random seed to override the default
        (default {bf:123456789}).{p_end}
{synopt :{opth dist:ribution(string)}}Distribution for generating synthetic
        {bf:b} vectors. One of: {bf:normal}, {bf:uniform}, or {bf:laplace}
        (default {bf:normal}). Requires {bf:simulate}.{p_end}
{synopt :{opt part:ial}}Run the t-test on the partial NRMSE: during
        simulation, the entries in {bf:C} are preserved and the entries in
        {bf:M} are simulated.{p_end}
{synopt :{opt sim:ulate}}Perform a parametric Monte Carlo simulation by
        generating synthetic right-hand side vectors {bf:b}. Otherwise, execute
        a nonparametric bootstrap procedure on residuals without
        re-estimation.{p_end}
{synopt:{opth l:evel(#)}}Set confidence level (default {bf:95}){p_end}

{synoptline}
{p2colreset}{...}

{marker remarks}{...}
{title:Remarks}

{pstd}
{break}For Python users, there is a standalone Python implementation
{browse "https://pypi.org/project/pytmpinv/"} with the same functionality.
{break}Likewise, for R users, there is an R equivalent
{browse "https://cran.r-project.org/web/packages/rtmpinv/"}.
{break}For a Python-based Stata alternative, which solves the second step for
any {it:α} ∈ [0, 1] and chooses {it:α} by cross-validation, consult
{helpb tmpinv}; for a wrapper with pre- and postestimation options, consult
{helpb tmpinvi}. For {it:α} = 1, {cmd:tmpinvl2} and {helpb tmpinv} give the
same results (up to the solver accuracy of {helpb tmpinv}).

{pstd}
To ensure cross-platform reproducibility, all CLSP implementations use a
{bf:modified condition number function} based on singular values, with a
relative cutoff equal to {bf:condtolerance * the largest singular value}.

{pstd}
The same estimator is available in Python
({browse "https://pypi.org/project/pytmpinv/":pytmpinv}), R
({browse "https://cran.r-project.org/package=rtmpinv":rtmpinv}), Julia
({browse "https://github.com/econcz/TMPinv.jl":TMPinv.jl}, a port of rtmpinv)
and MATLAB ({browse "https://github.com/econcz/mtmpinvl2":mtmpinvl2}); their
READMEs contain the same examples with their output.

{marker examples}{...}
{title:Examples}

        * AP (TM), based on a symmetric input-output table, with 10% of
        * known values
        {cmd:. clear}
        {cmd:. local seed = 123456789}
        {cmd:. set   seed  `seed'}

        * sample (dataset)
        {cmd:. local m      = 20}
        {cmd:. local p      = 20}
        {cmd:. mata: X_true =     rnormal(`m', `p',  0,  1 )}
        {cmd:. mata: X_true =         abs( X_true + X_true') / 2.0}
        {cmd:. mata:            st_matrix("X_true", X_true)}
        {cmd:. mata: P      =       order(runiform(`m' * `p', 1), 1)}
        {cmd:. mata: idx    = (1::(`m' * `p'))[P][1..floor(0.1 * (`m' * `p'))]}

        * model
        {cmd:. mata: M      = I(`m' * `p')[idx,.]}
        {cmd:. mata:            st_matrix("M",    M    )}
        {cmd:. mata: b_row  =  quadrowsum(X_true)}
        {cmd:. mata:            st_matrix("brow", b_row)}
        {cmd:. mata: b_col  =  quadcolsum(X_true)'}
        {cmd:. mata:            st_matrix("bcol", b_col)}
        {cmd:. mata: b_val  =         vec(X_true)[idx,.]}
        {cmd:. mata:            st_matrix("bval", b_val)}
        {cmd:. local l      = 0}
        {cmd:. local u      = .}
        {cmd:. local LHS    "brow(brow) bcol(bcol) bval(bval) model(M) sym"}
        {cmd:. quiet tmpinvl2 full,  `LHS' lower(`l') upper(`u') r(1)}

        * results
        {cmd:. display "true X:"}
        {cmd:. matlist X_true}
        {cmd:. display "X_hat: "}
        {cmd:. matlist e(X)}
        {cmd:. mata: ss_res = sum((st_matrix("X_true")  - st_matrix("e(X)"))         :^2)}
        {cmd:. mata: ss_tot = sum((st_matrix("X_true") :- mean(st_matrix("X_true"))) :^2)}
        {cmd:. mata: st_numscalar("r2_user", 1 - ss_res/ss_tot)}
        {cmd:. di as res %-32s "R2_user_defined:" %5.4f r2_user}
        {cmd:. estat ttest, samplesize(30) seed(`seed') distribution(normal)}

        * AP (TM), based on a trade matrix, with a zero diagonal and 20% of
        * known values (computation is slow)
        {cmd:. clear}
        {cmd:. local seed = 123456789}
        {cmd:. set   seed  `seed'}

        * sample (dataset)
        {cmd:. local m      = 40}
        {cmd:. local p      = 40}
        {cmd:. mata: X_true =     rnormal(`m', `p',  0,  1 )}
        {cmd:. mata:                _diag(X_true, 0)}
        {cmd:. mata:            st_matrix("X_true", X_true)}
        {cmd:. mata: P      =       order(runiform(`m' * `p', 1), 1) }
        {cmd:. mata: idx    = (1::(`m' * `p'))[P][1..floor(0.2 * (`m' * `p'))]}

        * model
        {cmd:. mata: M      = I(`m' * `p')[idx,.]}
        {cmd:. mata:            st_matrix("M",    M    )}
        {cmd:. mata: b_row  =  quadrowsum(X_true)}
        {cmd:. mata:            st_matrix("brow", b_row)}
        {cmd:. mata: b_col  =  quadcolsum(X_true)'}
        {cmd:. mata:            st_matrix("bcol", b_col)}
        {cmd:. mata: b_val  =         vec(X_true)[idx,.]}
        {cmd:. mata:            st_matrix("bval", b_val)}
        {cmd:. local l      = 0}
        {cmd:. local u      = .}
        {cmd:. local LHS    "brow(brow) bcol(bcol) bval(bval) model(M) zerod sym"}
        {cmd:. quiet tmpinvl2 20 20, `LHS' lower(`l') upper(`u') r(1)}

        * results
        {cmd:. display "true X:"}
        {cmd:. matlist X_true}
        {cmd:. display "X_hat: "}
        {cmd:. matlist e(X)}
        {cmd:. mata: ss_res = sum((st_matrix("X_true")  - st_matrix("e(X)"))         :^2)}
        {cmd:. mata: ss_tot = sum((st_matrix("X_true") :- mean(st_matrix("X_true"))) :^2)}
        {cmd:. mata: st_numscalar("r2_user", 1 - ss_res/ss_tot)}
        {cmd:. di as res %-32s "R2_user_defined:" %5.4f r2_user}
        {cmd:. estat ttest, samplesize(30) seed(`seed') distribution(normal)}

        * AP (TM) 3 x 3 with known row and column sums: lower, upper and
        * cell-specific bounds
        {cmd:. clear}
        {cmd:. matrix brow = (1 \ 10 \ 10)}
        {cmd:. matrix bcol = (1 \ 10 \ 10)}
        {cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol)}
        {cmd:. matlist e(X), format(%9.4f)}
        {cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) lower(0)}
        {cmd:. matlist e(X), format(%9.4f)}
        {cmd:. display "step1: " e(step1) ", rho = " %6.4f e(rho)}

{cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) lower(0 0 0 0 0 0 0 0 5) upper(. . . . 4.5 . . . 5)}
        {cmd:. matlist e(X), format(%9.4f)}
        {cmd:. display "step1: " e(step1) ", rho = " %6.4f e(rho)}
        {cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) lower(0) upper(4.6)}
        {cmd:. matlist e(X), format(%9.4f)}
        {cmd:. display "step1: " e(step1) ", rho = " %6.4f e(rho) ", residual = " %6.4f e(residual)}

        * AP (TM) 3 x 3 with x >= 0: a zero diagonal as soft model rows vs. exact
        * zeros via bounds
        {cmd:. matrix brow = (10 \ 1 \ 1)}
        {cmd:. matrix bcol = (10 \ 1 \ 1)}
        {cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) lower(0) zerodiagonal}
        {cmd:. matlist e(X), format(%9.4f)}
        {cmd:. display "zerodiagonal: rho = " %6.4f e(rho)}
        {cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) lower(0) exactdiagonal}
        {cmd:. matlist e(X), format(%9.4f)}
        {cmd:. display "exactdiagonal: rho = " %6.4f e(rho)}

        * AP (TM) 5 x 5 trade matrix with a zero diagonal and feasible totals
        {cmd:. set seed 42}
        {cmd:. mata: X_true = (2 * runiform(5, 5)) :* (1 :- I(5)); st_matrix("X_true", X_true)}
        {cmd:. mata: st_matrix("brow", rowsum(X_true)); st_matrix("bcol", colsum(X_true)')}
        {cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) lower(0) exactdiagonal}
        {cmd:. mata: diagonal(st_matrix("e(X)"))'}
        {cmd:. display "residual = " %8.1e e(residual)}

        * AP (TM) 3 x 3 with inconsistent totals (row sums: 21, column sums: 22)
        {cmd:. matrix brow = (1 \ 10 \ 10)}
        {cmd:. matrix bcol = (1 \ 10 \ 11)}
        {cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol)}

{cmd:. display "unbounded: rho = " %6.4f e(rho) ", final = " e(final_status) ", solver = " e(solver)}
        {cmd:. matlist e(X), format(%9.4f)}
        {cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) lower(0)}

{cmd:. display "x >= 0: rho = " %6.4f e(rho) ", final = " e(final_status) ", solver = " e(solver)}
        {cmd:. matlist e(X), format(%9.4f)}

        * AP (TM) 5 x 5 with x >= 0 and 6 noisy known values (an inconsistent
        * system), followed by the results
        {cmd:. clear}
        {cmd:. set seed 4}
        {cmd:. mata: X_true = 3 * runiform(5, 5); X_true = X_true :* (runiform(5, 5) :>= 0.3)}
        {cmd:. mata: idx = order(runiform(25, 1), 1)[1..6]; M = I(25)[idx, .]}

{cmd:. mata: st_matrix("M", M); st_matrix("bval", M * vec(X_true') + 0.3 * rnormal(6, 1, 0, 1))}
        {cmd:. mata: st_matrix("brow", rowsum(X_true)); st_matrix("bcol", colsum(X_true)')}
        {cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) bval(bval) model(M) lower(0)}
        {cmd:. matlist e(X), format(%9.4f)}
        {cmd:. display "rho = " %6.4f e(rho) ", residual = " %6.4f e(residual) ", rank = " e(rank)}

{cmd:. display "step1: " e(step1) ", rho: " e(rho_source) ", final: " e(final_status) ", solver: " e(solver)}

{cmd:. display "kkt_error = " %8.1e e(kkt_error) ", bound_error = " %8.1e e(bound_error) ", eq_error = " %8.1e e(eq_error)}
        {cmd:. tmpinvl2}
        {cmd:. estat ttest, samplesize(30) seed(4) partial}

        * AP (TM) 3 x 3 symmetric table with an asymmetric cell-specific bound:
        * replacevalue() and keepestimates
        {cmd:. matrix brow = (3 \ 5 \ 4)}
        {cmd:. matrix bcol = (3 \ 5 \ 4)}

{cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) lower(0) upper(. 0.1 . . . . . . .) symmetric}
        {cmd:. matlist e(X), format(%9.4f)}
        {cmd:. matlist e(replaced)}

{cmd:. quiet tmpinvl2 full, brow(brow) bcol(bcol) lower(0) upper(. 0.1 . . . . . . .) symmetric keepestimates}
        {cmd:. matlist e(X), format(%9.4f)}

{marker results}{...}
{title:Stored results}

{pstd}
{cmd:tmpinvl2} stores the following in {cmd:e()}:
{break}(developers may be interested in {cmd:. ereturn list, all})

{synoptset 23 tabbed}{...}
{p2col 5 23 26 2: Scalars}{p_end}
{synopt:{cmd:e(N)}}number of observations{p_end}
{synopt:{cmd:e(r)}}number of refinement iterations performed in the first step
       {p_end}
{synopt:{cmd:e(rcond)}}relative cutoff on the singular values ({bf:0} - the
       default cutoff, {bf:-1} - the tolerance){p_end}
{synopt:{cmd:e(tolerance)}}tolerance of the estimator{p_end}
{synopt:{cmd:e(alpha)}}regularization parameter (weight) in the final convex
       program of the CLSP estimator; for {cmd:tmpinvl2} always {bf:1} (added
       for compatibility with the Python-based {helpb tmpinv}){p_end}
{synopt:{cmd:e(rank)}}effective rank of {bf:A}{bf:Z} (the rank of
       {bf:A}ₖ){p_end}
{synopt:{cmd:e(rho)}}smallest residual norm ‖{bf:b} − {bf:w}*‖₂ within the
       numerical range of {bf:A} under the bounds (missing with
       {bf:nofinal}){p_end}
{synopt:{cmd:e(residual)}}residual norm ‖{bf:b} − {bf:A}{bf:z}‖₂{p_end}
{synopt:{cmd:e(kappaC)}}spectral condition number of [{bf:C}, {bf:S}]{p_end}
{synopt:{cmd:e(kappaB)}}spectral condition number of {bf:B} = {bf:A}⁺[{bf:C},
       {bf:S}]{p_end}
{synopt:{cmd:e(kappaA)}}spectral condition number of {bf:A}{p_end}
{synopt:{cmd:e(rmsa)}}total RMSA of [{bf:C}, {bf:S}] (after
       {cmd:estat corr}){p_end}
{synopt:{cmd:e(r2_partial)}}R² for {bf:M} in {bf:A}{p_end}
{synopt:{cmd:e(nrmse)}}root mean square error calculated from {bf:A} and
       normalized by standard deviation (NRMSE){p_end}
{synopt:{cmd:e(nrmse_partial)}}root mean square error calculated from {bf:M} in
       {bf:A} and normalized by standard deviation (NRMSE){p_end}
{synopt:{cmd:e(slack_sign)}}{bf:1} if the slacks of {bf:S} are non-negative,
       {bf:0} otherwise{p_end}
{synopt:{cmd:e(scale)}}{bf:1} if the columns of {bf:A}{bf:Z} are equilibrated,
       {bf:0} otherwise{p_end}
{synopt:{cmd:e(n_fixed)}}number of components of {bf:z} in the final working set of
       Step 1 (fixed at a bound; a free component can also end at a bound){p_end}
{synopt:{cmd:e(kkt_error)}}KKT error of the bounded Step 1{p_end}
{synopt:{cmd:e(bound_error)}}largest bound violation of {bf:z}{p_end}
{synopt:{cmd:e(eq_error)}}equality error ‖{bf:A}ₖ{bf:z} − {bf:w}*‖₂ of
       Step 2 (missing with {bf:nofinal}){p_end}
{p 8 8 2}(the scalars and macros of the CLSP model and all matrices except
{cmd:e(X)} and {cmd:e(replaced)} refer to the full model or to the block at
{cmd:e(model_i)}){p_end}

{p2col 5 23 26 2: Macros}{p_end}
{synopt:{cmd:e(cmdline)}}command as typed{p_end}
{synopt:{cmd:e(cmd)}}{cmd:tmpinvl2}{p_end}
{synopt:{cmd:e(estat_cmd)}}program used to implement {cmd:estat}{p_end}
{synopt:{cmd:e(title)}}estimator title{p_end}
{synopt:{cmd:e(model_i)}}position within the reduced model{p_end}
{synopt:{cmd:e(model_n)}}number of reduced problems{p_end}
{synopt:{cmd:e(sweeps)}}number of block sweeps in the reduced model ({bf:.} in
       the full model){p_end}
{synopt:{cmd:e(reduced)}}{cmd:.ster} file of the blocks (reduced model){p_end}
{synopt:{cmd:e(fit_id)}}identifier of the estimation{p_end}
{synopt:{cmd:e(final)}}presence of the second step in estimation, {bf:True} or
       {bf:False}{p_end}
{synopt:{cmd:e(step1)}}status of Step 1 (e.g. {bf:converged}){p_end}
{synopt:{cmd:e(rho_source)}}source of {bf:w}* (e.g. {bf:pinv} or
       {bf:bvls}){p_end}
{synopt:{cmd:e(final_status)}}status of Step 2 (e.g. {bf:optimal},
       {bf:skipped}, or {bf:fallback: }{it:reason}){p_end}
{synopt:{cmd:e(solver)}}solver of Step 2 ({bf:dual Newton (Mata)} or
       {bf:none (anchor feasible)}){p_end}
{synopt:{cmd:e(seed)}}random seed in the Monte Carlo-based t-test{p_end}
{synopt:{cmd:e(distribution)}}distribution for generating simulated {bf:b}
            vectors in the Monte Carlo-based t-test{p_end}

{p2col 5 23 26 2: Matrices}{p_end}
{synopt:{cmd:e(X)}}m×p matrix of the full solution{p_end}
{synopt:{cmd:e(replaced)}}m×p matrix of the cells of {cmd:e(X)} set to the
       replacement value ({bf:1}) or not ({bf:0}){p_end}
{synopt:{cmd:e(zhat0)}}vector of the unbounded first-step estimate
       {bf:A}ₖ⁺{bf:b}, the anchor of Step 2{p_end}
{synopt:{cmd:e(zhat)}}vector of the first-step estimate{p_end}
{synopt:{cmd:e(z)}}vector of the final solution. If the second step is
       disabled, it equals {bf:ẑ}{p_end}
{synopt:{cmd:e(x)}}m×p matrix containing the variable component of {bf:z}{p_end}
{synopt:{cmd:e(y)}}vector containing the slack component of {bf:z}{p_end}
{synopt:{cmd:e(x_lb)}}vector of the lower bounds on the cells (missing if
       unbounded){p_end}
{synopt:{cmd:e(x_ub)}}vector of the upper bounds on the cells (missing if
       unbounded){p_end}
{synopt:{cmd:e(z_lower)}}lower bound of the diagnostic interval (confidence
       band) based on {it:κ}({bf:A}) for {bf:z}{p_end}
{synopt:{cmd:e(z_upper)}}upper bound of the diagnostic interval (confidence
       band) based on {it:κ}({bf:A}) for {bf:z}{p_end}
{synopt:{cmd:e(x_lower)}}lower bound of the diagnostic interval (confidence
       band) based on {it:κ}({bf:A}) for {bf:x}{p_end}
{synopt:{cmd:e(x_upper)}}upper bound of the diagnostic interval (confidence
       band) based on {it:κ}({bf:A}) for {bf:x}{p_end}
{synopt:{cmd:e(y_lower)}}lower bound of the diagnostic interval (confidence
       band) based on {it:κ}({bf:A}) for {bf:y}{p_end}
{synopt:{cmd:e(y_upper)}}upper bound of the diagnostic interval (confidence
       band) based on {it:κ}({bf:A}) for {bf:y}{p_end}

{p2col 5 23 26 2: Functions}{p_end}
{synopt:{cmd:e(sample)}}marks estimation sample{p_end}
{p2colreset}{...}

{pstd}
In addition to the above, the following is stored in {cmd:r()}:

{synoptset 23 tabbed}{...}
{p2col 5 23 26 2: Macros}{p_end}
{synopt:{cmd:r(inverse)}}type of the generalized inverse ({bf:Moore-Penrose} or
       {bf:Bott-Duffin}){p_end}
{synopt:{cmd:r(x_bounds)}}bounds on the cells as displayed in the summary{p_end}

{p2col 5 23 26 2: Matrices}{p_end}
{synopt:{cmd:r(rmsa_i)}}summary statistics for RMSA after dropping one row in
       [{bf:C}, {bf:S}] ({bf:i} indicates each row){p_end}
{synopt:{cmd:r(rmsa_dkappaC)}}summary statistics for changes in {bf:e(kappaC)}
       after dropping one row in [{bf:C}, {bf:S}]{p_end}
{synopt:{cmd:r(rmsa_dkappaB)}}summary statistics for changes in {bf:e(kappaB)}
       after dropping one row in [{bf:C}, {bf:S}]{p_end}
{synopt:{cmd:r(rmsa_dkappaA)}}summary statistics for changes in {bf:e(kappaA)}
       after dropping one row in [{bf:C}, {bf:S}]{p_end}
{synopt:{cmd:r(rmsa_dnrmse)}}summary statistics for changes in {bf:e(nrmse)}
       after dropping one row in [{bf:C}, {bf:S}]{p_end}
{synopt:{cmd:r(rmsa_dzhat)}}summary statistics for changes in {bf:e(zhat)}
       (L2 norm) after dropping one row in [{bf:C}, {bf:S}]{p_end}
{synopt:{cmd:r(rmsa_dz)}}summary statistics for changes in {bf:e(z)}
       (L2 norm) after dropping one row in [{bf:C}, {bf:S}]{p_end}
{synopt:{cmd:r(rmsa_dx)}}summary statistics for changes in {bf:e(x)}
       (L2 or Frobenius norm) after dropping one row in [{bf:C}, {bf:S}]{p_end}
{synopt:{cmd:r(z_lower)}}summary statistics for the lower bound of the
       diagnostic interval (confidence band) based on {it:κ}({bf:A}) for
       {bf:z}{p_end}
{synopt:{cmd:r(z_upper)}}summary statistics for the upper bound of the
       diagnostic interval (confidence band) based on {it:κ}({bf:A}) for
       {bf:z}{p_end}
{synopt:{cmd:r(x_lower)}}summary statistics for the lower bound of the
       diagnostic interval (confidence band) based on {it:κ}({bf:A}) for
       {bf:x}{p_end}
{synopt:{cmd:r(x_upper)}}summary statistics for the upper bound of the
       diagnostic interval (confidence band) based on {it:κ}({bf:A}) for
       {bf:x}{p_end}
{synopt:{cmd:r(y_lower)}}summary statistics for the lower bound of the
       diagnostic interval (confidence band) based on {it:κ}({bf:A}) for
       {bf:y}{p_end}
{synopt:{cmd:r(y_upper)}}summary statistics for the upper bound of the
       diagnostic interval (confidence band) based on {it:κ}({bf:A}) for
       {bf:y}{p_end}
{p2colreset}{...}

{pstd}
Note that results stored in r() are updated when the command is replayed and
will be replaced when any r-class command is run after the estimation command,
including {cmd:estat corr} and {cmd:estat ttest}.

{marker warnings}{...}
{title:Warnings and troubleshooting}

{pstd}
{cmd:tmpinvl2} reports numerical problems as notes ({cmd:note: ...}). The
estimates are still returned after a note, and the outcome is recorded in
{cmd:e(step1)} (Step 1: {it:converged}, {it:bvls fallback} (the active set was
continued after {cmd:iterationlimit()} passes) or {it:not converged: <reason>})
and {cmd:e(final_status)} (Step 2: {it:optimal}, {it:fallback: <reason>} or
{it:skipped}), together with the achieved errors {cmd:e(kkt_error)},
{cmd:e(bound_error)} and {cmd:e(eq_error)}. A fit is usable as intended if
{cmd:e(step1)} is {it:converged} or {it:bvls fallback} and {cmd:e(final_status)}
does not start with {it:fallback}.

{pstd}
The notes, their meaning and remedies:

{phang}{bf:note: User-provided S is ignored in the reduced model.}{p_end}
{pmore}{cmd:slackvars()} together with a reduced model. {it:Remedy:} fit the
full model to use signed slacks.{p_end}

{phang}{bf:note: Reduced model: the block sweeps did not converge in … sweeps (…); increase sweep_limit.}{p_end}
{pmore}The last table is returned; it may not reproduce the totals. {it:Remedy:}
increase {cmd:sweeplimit()} or use larger blocks.{p_end}

{phang}{bf:note: Bounded least-squares active set did not converge (iteration_limit); the active set was continued (<N> passes)}{p_end}
{pmore}The active-set method of the bounded Step 1 reached
{cmd:iterationlimit()} passes; it was continued, converged after {it:N} passes
and passed the KKT verification; {cmd:e(step1)} is {it:bvls fallback}.
{it:Remedy:} usually none, since the result is a verified bounded least-squares
solution. If the note occurs often, equilibrate the columns ({cmd:scale}) or
increase {cmd:iterationlimit()}.{p_end}

{phang}{bf:note: Bounded least-squares active set did not converge (<reason>); the last feasible estimate is kept}{p_end}
{pmore}The active-set method cycled ({it:cycle}), or its solution failed the KKT
verification ({it:KKT error … > tol_g = …}). {cmd:e(zhat)} is the last feasible
point of the active-set method: it satisfies the bounds but is not a verified
minimizer; {cmd:e(step1)} is {it:not converged: <reason>}, and
{cmd:e(kkt_error)} reports its KKT violation. Step 2 is still run, but its
target {bf:w}* is then not the bounded least-squares fit. {it:Remedy:} do not
use the estimate as a least-squares solution; equilibrate the columns with
{cmd:scale} (or rescale the columns and the bounds yourself), or discard
near-null directions with a larger {cmd:rcond()}.{p_end}

{phang}{bf:note: Step 2 failed (<reason>); falling back to zhat}{p_end}
{pmore}The solution of Step 2 was not accepted: the dual Newton method did not
converge ({it:dual Newton did not converge (‖B·u − c‖₂ = …)}), or its solution
failed the verification ({it:verification failed: …},
{it:objective … exceeds that of zhat, …}). The Step 1 estimate is returned
({cmd:e(z)} = {cmd:e(zhat)}), {cmd:e(final_status)} is {it:fallback: <reason>},
and {cmd:e(residual)} is that of {bf:ẑ}. {it:Remedy:} the Step 1 estimate
remains a (bounded) least-squares solution, and only the minimum-norm selection
is lost. Try {cmd:scale} or, for a nearly rank-deficient system, a larger
{cmd:rcond()}. Without active bounds or signed slacks and with a diagonal
{bf:Z}, Step 2 does not change {bf:ẑ}, and {cmd:nofinal} skips it.{p_end}

{pstd}
The notes of {cmd:estat corr} and {cmd:estat ttest} are those of
{help clsp##warnings:clsp}. Invalid inputs (e.g. totals of the wrong length,
{cmd:model()} without {cmd:bval()}, malformed bounds, an invalid specification
of the reduced model or {cmd:symmetric} for a non-square table) stop with an
error message that names the problem.

{marker limitations}{...}
{title:Limitations}

{phang}{c -} {bf:Soft totals and known values.} The totals, the known values and
the rows of {cmd:zerodiagonal} are least-squares rows: in an inconsistent
system, they are traded off against each other and are not met exactly. Exact
restrictions are available only as bounds (non-negativity, upper limits, fixed
cells by equal bounds, {cmd:exactdiagonal}); signed slacks ({cmd:slackvars()})
make a total an inequality only on its feasible side.{p_end}
{phang}{c -} {bf:Reduced model.} If every block keeps the nonzero singular
directions needed for its least-squares update (as with the default cutoff), the
sweeps of a reduced model converge toward a least-squares fit of the full
problem, but not necessarily toward the minimum-norm (Step 2) solution of the
full model, so that the estimate differs from the full-model estimate when the
least-squares solution is not unique. A cutoff {cmd:rcond()} applies to the
singular values of each block separately, so that the sweeps then fit another
objective than the full model with the same cutoff, and the result depends on
the partition {cmd:reduced()}. The convergence is linear and can be slow (one
CLSP fit per block and sweep); reaching {cmd:sweeplimit()} issues a note. The
model rows must select cells, signed slacks and grouped totals ({it:i}, {it:j} >
1) are not supported, and the stored diagnostics refer to the block fits of the
last sweep only ({cmd:e(model_i)}, {cmd:e(model_n)}).{p_end}
{phang}{c -} {bf:Symmetrization after the fit.} {cmd:symmetric} averages the
estimate with its transpose after the fit: asymmetric bounds can then be
violated (the cells concerned are set to {cmd:replacevalue()}), and known cells
are preserved only if their mirror cells are known with the same values.{p_end}
{phang}{c -} {bf:Step 2 needs active bounds.} Without bounds (and signed
slacks), Step 2 returns the Step 1 estimate for every {it:α}.{p_end}
{phang}{c -} {bf:α = 1 only.} {cmd:tmpinvl2} solves Step 2 at {it:α} = 1; the
Lasso and the Elastic Net require {helpb tmpinv} (Python).{p_end}
{phang}{c -} {bf:Heuristic diagnostics.} The t-tests, the sensitivity bands and
the correlogram are heuristic diagnostics without statistical coverage (see
{help clsp##limitations:clsp}).{p_end}
{phang}{c -} {bf:Dense matrices.} All matrices are dense, and the number of
unknowns is {it:mp}: the canonical matrix of a full model has ({it:m} + {it:p} +
{it:l}) × {it:mp} entries, and its singular value decomposition and the
({it:mp}) × ({it:mp}) projector {bf:Z} are computed and stored. larger tables
require the reduced model or another method.{p_end}

{marker whatsnew}{...}
{title:What's new in version 2.0.1}

{pstd}
Version 2.0.1 fixes the defects found in an external review:

{p 8 10 2}
- in the reduced model with more than one block, {bf:r()} > 1 is an error
(code 198): the blocks built their slacks from their own residuals, so that
the sweeps did not minimize a common objective;

{p 8 10 2}
- the sweeps stop when the largest change of a cell is below
{bf:tolerance()}·max|{bf:X}| (instead of max(1, max|{bf:X}|)): the threshold
scales with the table, which fixes the premature stop in small units (the
number of sweeps can still change with the units);

{p 8 10 2}
- requires {bf:lclspl2.mlib} 2.0.1 (the bound tolerance of the first step).

{title:What's new in version 2.0.0}

{pstd}
Version 2.0.0 ports the CLSP 5.0 methodology of {bf:pytmpinv} 5.0.0 at
{it:α} = 1 to Mata (full parity: the results agree with {bf:pytmpinv} up
to rounding) and requires {helpb clspl2} 2.0.0:

{p 8 10 2}
- the bounds on the cells are enforced exactly by CLSP (block-wise in the
reduced model) instead of being repaired afterwards; {bf:replacevalue()} is a
safeguard for non-converged blocks and violations after symmetrization, with
the replaced cells marked in the new {cmd:e(replaced)}, and the new
{bf:keepestimates} disables it;{p_end}
{p 8 10 2}
- the reduced model is estimated by block-coordinate (Gauss-Seidel) sweeps
(new {bf:sweeplimit()} and {cmd:e(sweeps)}), so that the reduced solution is
fitted to the row and column totals of the full table; a reduced model
without {bf:model()} rows is supported, and {cmd:e(sample)} is kept when a
block is loaded (it was empty after the estimation of a reduced
model);{p_end}
{p 8 10 2}
- the default {bf:saving()} file is unique to each estimation (it was
{cmd:./tmpinvl2.ster}, so that a later reduced fit replaced the blocks of a
stored one), a block is loaded only from the file of its own estimation and
only if it is the requested block, and a quoted {bf:saving()} path (e.g. with
spaces) is accepted and kept in {cmd:e(cmdline)};{p_end}
{p 8 10 2}
- new options {bf:exactdiagonal}, {bf:noslacksign} (the slacks of {bf:S} are
non-negative by default), and {bf:scale};{p_end}
{p 8 10 2}
- new stored results of the CLSP model: {cmd:e(rank)}, {cmd:e(rho)},
{cmd:e(residual)}, {cmd:e(zhat0)}, {cmd:e(x_lb)}, {cmd:e(x_ub)}, the statuses of
both steps, and the achieved errors; the summary of a block displays the number
of sweeps;{p_end}
{p 8 10 2}
- an unknown option produces an error instead of being ignored,
{cmd:estat ttest} without a finite NRMSE sample (e.g. no {bf:model()} rows)
only a note instead of the error "no observations", and a missing or older
{cmd:lclspl2.mlib} an error that names the library.{p_end}

{title:Author}

{pstd}
{bf:Ilya Bolotov}
{break}Prague University of Economics and Business
{break}Prague, Czech Republic
{break}{browse "mailto:ilya.bolotov@vse.cz":ilya.bolotov@vse.cz}

{pstd}
    Thanks for citing this software and my works on the topic:

{p 8 8 2}
Bolotov, I. (2026). TMPINVL2: Stata module solving Tabular Matrix Problems via
    Pseudoinverse Estimation (TMPinv) is a modular two-step estimator for
    solving underdetermined, ill-posed, or structurally constrained allocation
    problems using least-squares and convex optimization. Available from
    {browse "https://ideas.repec.org/c/boc/bocode/s459697.html"}.

{p 8 8 2}
    Bolotov, I. (2025). CLSP: Linear Algebra Foundations of a Modular Two-Step
    Convex Optimization-Based Estimator for Ill-Posed Problems. Mathematics,
    13, 3476. Available from {browse "https://doi.org/10.3390/math13213476"}.
                                                                                
