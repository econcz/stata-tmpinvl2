*! version 2.0.1  02dec2026  I I Bolotov
program define tmpinvl2, eclass byable(recall)
	version 15.1
	/*
		Tabular Matrix Problems via Pseudoinverse Estimation (TMPinv) writes
		a table with known row and column totals, known cells and bounds on
		the cells (allocation problems, transaction matrices or input–output
		tables) as an allocation problem, AP (TM), of Convex Least Squares
		Programming (CLSP) and estimates it in two steps: (1) a pseudoinverse
		estimate of the canonical system, with the bounds on the cells
		enforced exactly; (2) a verified Ridge-type correction (α = 1) by the
		Mata engine of clspl2. The totals and the known cells are least-squares
		rows. A reduced model is estimated by block-coordinate (Gauss–Seidel)
		sweeps over contiguous blocks of the table, as in pytmpinv 5.0.0; the
		cutoff rcond is applied to each block separately, so that the result
		depends on the partition.

		Author: Ilya Bolotov, MBA, Ph.D.
		Date: 27 November 2026
	*/
	tempname vars
	// check for third-party packages from SSC
	cap which clspl2
	if _rc {
		di as err "clspl2 not found; install from SSC"
		exit 499
	}
	// replay last result
	if replay() {
		if _by() {
			error 190
		}
		cap conf mat e(X)
		if _rc {
			di as err "results of tmpinvl2 not found"
			exit 301
		}
		syntax, [REDuced(numlist int max=1 >=-`e(model_n)' <=`e(model_n)')]
		_update `reduced'							   // switch result
		clspl2										   // print summary
		exit 0
	}
	// syntax
	syntax																	///
	[anything] [if] [in], [													///
		REDuced(int -1) BROW(string) BCOL(string) BVAL(string)				///
		Slackvars(string) MODel(string) i(int 1) j(int 1) ZERODiagonal		///
		EXACTdiagonal SYMmetric LOWERbound(numlist miss)					///
		UPPERbound(numlist miss) REPLACEvalue(numlist miss max=1)			///
		KEEPestimates noSLACKSign SCALE SWEEPlimit(int 100) r(int 1)		///
		Z(name) RCOND(real 0) TOLerance(real -1) ITERationlimit(int 0)		///
		noFINAL																///
		CONDTOLerance(real 1e-14) SAving(string) *							///
	]
	// adjust and preprocess options for the TMPinvL2 Mata code
	if (`"`options'"' != "" & ! ustrregexm(`"`anything'"', "^estat", 1))      {
		di as err `"option `options' not allowed"'
		exit 198
	}
	loc options             `"`options'    reduced(`reduced')"'
	if           ustrregexm( `"`anything'"',       "^estat",     1)           {
		_estat `=ustrregexrf(`"`anything'"',       "^estat", "", 1)', `options'
		exit 0
	}
	else if      ustrregexm( `"`anything'"',       "\d+",        1)           {
		cap numlist          `"`anything'"',       int range(>=1) min(2) max(2)
		if _rc             == 125 {
			di as err                 "Each reduced block must be at "		///
									  "least (3, 3), i.e. 2×2 data blocks."
			exit 198
		}
		else if _rc {
			di as err                 "reduced must be a pair of whole "	///
									  "numbers (rows, columns), each ≥ 3."
			exit 198
		}
		mata:    rm_list   =          strtoreal(tokens("`r(numlist)'"));
		mata:    if (any(rm_list :< 3)) {                                   ///
			         errprintf("Each reduced block must be at least (3, " + ///
			                   "3), i.e. 2×2 data blocks.\n");              ///
			         exit(198);                                             ///
			     };;
		loc      full                 "False"
	}
	else                                                                      {
		mata:    rm_list   =          .,.;
		loc      full                 "True"
	}
	if ("`brow'" == ""            |  "`bcol'"                == "")           {
		di as err                     "Both b_row and b_col must be provided."
		exit 198
	}
	if ("`brow'"                                             != "")           {
			   cap unab varlist :     `brow',      max(1)
		loc rc =   _rc
		if _rc cap conf mat           `brow'
		else       loc  brow          `varlist'
		if _rc     &  `rc' != 103 {
			di as err                 "brow: `brow'"
			di as err                 "invalid varname or matrix"
			exit cond(`rc' == 103, 103, 198)
		}
		else       if `rc' == 103 error 103
	}
	if ("`bcol'"                                             != "")           {
			   cap unab varlist :     `bcol',      max(1)
		loc rc =   _rc
		if _rc cap conf mat           `bcol'
		else       loc  bcol          `varlist'
		if _rc     &  `rc' != 103 {
			di as err                 "bcol: `bcol'"
			di as err                 "invalid varname or matrix"
			exit cond(`rc' == 103, 103, 198)
		}
		else       if `rc' == 103 error 103
	}
	if ("`bval'"                                             != "")           {
		if ("`model'"                                        == "")           {
			di as err                 "Both M and b_val must be defined."
			exit 198
		}
			   cap unab varlist :     `bval',      max(1)
		loc rc =   _rc
		if _rc cap conf mat           `bval'
		else       loc  bval          `varlist'
		if _rc     &  `rc' != 103 {
			di as err                 "bval: `bval'"
			di as err                 "invalid varname or matrix"
			exit cond(`rc' == 103, 103, 198)
		}
		else       if `rc' == 103 error 103
	}
	if ("`slackvars'"                                        != "")           {
			   cap unab varlist :     `slackvars'
		if _rc cap conf mat           `slackvars'
		else       loc  slackvars     `varlist'
		if _rc                                                                {
			di as err                 "slackvars: `slackvars'"
			di as err                 "invalid varlist or matrix"
			exit 198
		}
	}
	if ("`model'"                                            != "")           {
		if ("`bval'"                                         == "")           {
			di as err                 "Both M and b_val must be defined."
			exit 198
		}
			   cap unab varlist :     `model'
		if _rc cap conf mat           `model'
		else       loc  model         `varlist'
		if _rc                                                                {
			di as err                 "model: `model'"
			di as err                 "invalid varlist or matrix"
			exit 198
		}
	}
	if (`i' <  1            | `j'            <  1)                            {
		di as err "i must be a positive whole number."
		exit 198
	}
	if ("`zerodiagonal'" != ""    &  "`exactdiagonal'"       != "")           {
		di as err "must specify either zerodiagonal or exactdiagonal option"
		exit 198
	}
	if ("`replacevalue'" != ""    &  "`keepestimates'"       != "")           {
		di as err "must specify either replacevalue() or keepestimates option"
		exit 198
	}
	if (`r' <  1 | `iterationlimit' <  0 | `sweeplimit'       <  1)           {
		di as err "r() and sweeplimit() must be at least 1, "				///
		          "iterationlimit() non-negative"
		exit 198
	}
	if ("`z'"                                                != "")         ///
	conf mat  `z'
	if ! (`rcond'     == -1 | (`rcond'     >= 0 & `rcond'     < 1))           {
		di as err "rcond() must be -1 or lie in [0,1)"
		exit 198
	}
	if ! (`tolerance' == -1 | (`tolerance' >  0 & `tolerance' < 1))           {
		di as err "tolerance() must be -1 or lie in (0,1)"
		exit 198
	}
	tempfile             fit                           // the id of the fit
	glo   tmpinvl2_fits  =  0$tmpinvl2_fits   +   1    // survives clear all
	mata: st_local("fit_id", ustrregexra(pathbasename(st_local("fit"))   +  ///
	                         "_$tmpinvl2_fits" + "_"                     +  ///
	                         c("current_date") + c("current_time"),         ///
	                         "[^A-Za-z0-9]", "_"))
	loc   saving           `saving'                    // strip the quotes
	if (`"`saving'"'                                         == "")           {
		mata: st_local("saving", pathjoin(c("tmpdir"), "tmpinvl2_`fit_id'"))
	}
	sca                 `vars'    = ""				   // markout [if] [in]
	foreach name in     `slackvars' `model' `brow' `bcol' `bval'              {
		cap conf var    `name'
		if ! _rc sca    `vars'    =   `vars' +  " `name'"
	}
	tempvar              touse
	mark                `touse'  `if' `in'
	markout             `touse'  `=   `vars''
	mata:     b1 =J(0,1,.)
	if  "`brow'"         != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`brow'"           )))) ///
			  b1 =  st_data(.,  _st_varindex(tokens("`brow'"           )),  ///
			                                        "`touse'"             );;
		mata: if (J(0,0,.)        !=      st_matrix("`brow'"             )) ///
			  b1 =                        st_matrix("`brow'"              );;
	}
	mata:     b2 =J(0,1,.)
	if  "`bcol'"         != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`bcol'"           )))) ///
			  b2 =  st_data(.,  _st_varindex(tokens("`bcol'"           )),  ///
			                                        "`touse'"             );;
		mata: if (J(0,0,.)        !=      st_matrix("`bcol'"             )) ///
			  b2 =                        st_matrix("`bcol'"              );;
	}
	mata:     b3 =J(0,1,.)
	if  "`bval'"         != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`bval'"           )))) ///
			  b3 =  st_data(.,  _st_varindex(tokens("`bval'"           )),  ///
			                                        "`touse'"             );;
		mata: if (J(0,0,.)        !=      st_matrix("`bval'"             )) ///
			  b3 =                        st_matrix("`bval'"              );;
	}
	mata:     S  =J(0,0,.)
	if  "`slackvars'"    != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`slackvars'"      )))) ///
			  S =   st_data(.,  _st_varindex(tokens("`slackvars'"      )),  ///
			                                        "`touse'"             );;
		mata: if (J(0,0,.)        !=      st_matrix("`slackvars'"        )) ///
			  S =                         st_matrix("`slackvars'"         );;
	}
	mata:     M  =J(0,0,.)
	if  "`model'"        != ""                                                {
		mata: if (! hasmissing( _st_varindex(tokens("`model'"          )))) ///
			  M =   st_data(.,  _st_varindex(tokens("`model'"          )),  ///
			                                        "`touse'"             );;
		mata: if (J(0,0,.)        !=      st_matrix("`model'"            )) ///
			  M =                         st_matrix("`model'"             );;
	}
	mata:     Z  =J(0,0,.)
	if  "`z'"            != ""                                                {
		mata: if (J(0,0,.)        !=      st_matrix("`z'"                )) ///
			  Z  =                        st_matrix("`z'"                 );;
	}
	mata: lowerbound     =  J(0,1,.)
	mata: upperbound     =  J(0,1,.)
	if ("`lowerbound'"                                       != "")         ///
	mata: lowerbound     =  strtoreal(tokens("`lowerbound'"))'
	if ("`upperbound'"                                       != "")         ///
	mata: upperbound     =  strtoreal(tokens("`upperbound'"))'
	// estimate with the help of the TMPinvL2 Mata code
	mata: _tmpinvl2_X    =  .; _tmpinvl2_R = .; _tmpinvl2_n = .
	mata: _tmpinvl2_M    =  _tmpinvl2(colshape(b1,1), colshape(b2,1), S, M, ///
		                    colshape(b3,1), `i', `j',                       ///
		                    "`zerodiagonal'" != "", "`exactdiagonal'" != "", ///
		                    rm_list, "`symmetric'" != "", lowerbound,       ///
		                    upperbound, "`keepestimates'" != "",            ///
		                    strtoreal("`replacevalue'"),                    ///
		                    "`slacksign'" == "noslacksign" ? 0 : .,         ///
		                    `r', Z, `rcond',                                ///
		                    `tolerance' > 0 ? `tolerance' : .,              ///
		                    `iterationlimit' ? `iterationlimit' : .,        ///
		                    "`final'" != "" ? 0 : 1, `condtolerance',       ///
		                    "`scale'" != "", `sweeplimit', _tmpinvl2_X,     ///
		                    _tmpinvl2_R, _tmpinvl2_n)
	mata:         st_local(  "model_n",       strofreal(cols(_tmpinvl2_M)))
	mata:         st_local(  "sweeps",        strofreal(_tmpinvl2_n      ))
	// post the (block) models with the help of clspl2
	forval   k   =                                    1/`model_n'             {
		mata: CLSP           = _tmpinvl2_get(_tmpinvl2_M, `k')
		eret loc cmdline   tmpinvl2 `0'
		eret loc cmd       tmpinvl2
		eret loc estat_cmd tmpinvl2 estat
		eret loc title     TMPinv estimation
		eret loc full     `full'
		eret loc model_n  `model_n'
		eret loc model_i  `k'
		eret loc sweeps   `sweeps'
		if "`full'"        == "False"										///
		eret loc reduced   = ustrregexra(`"`saving'"',  "[.]ster", "", 1)
		qui  clspl2 ap,    post nested x esample(`touse')
		mata:     st_matrix("e(X)",               _tmpinvl2_X)
		mata:     st_matrix("e(replaced)",        _tmpinvl2_R)
		eret loc fit_id   `fit_id'
		if "`full'"        == "False"										///
		qui  est  save   "`e(reduced)'",									///
						  `=cond("`k'"=="1","replace","append")'
	}
	// update the result and display its summary
	_update `reduced'								   // switch result
	clspl2											   // print summary
	foreach s in  b1 b2 b3 S M Z rm_list lowerbound upperbound CLSP         ///
				  _tmpinvl2_M _tmpinvl2_X _tmpinvl2_R _tmpinvl2_n             {
		cap mata: mata drop  `s'                       // clean up
	}
end

program define _estat
	version 15.1
	// assert last result
	cap conf mat e(z)
	if _rc {
		di as err "results of tmpinvl2 not found"
		exit 301
	}
	// syntax
	syntax																	///
	[anything], [															///
		REDuced(int -1) *													///
	]
	_update `reduced'								   // switch result
	clspl2   estat `=ustrregexrf(`"`anything'"',"^estat","",1)',     `options'
end

program define _update, eclass
	version 15.1
	args reduced
	tempvar  es
	tempname hold
	if ("`e(full)'" == "False"                                )               {
		qui  g    byte    `es'           = e(sample)   // est use clears it
		_est hold         `hold',          copy		   // the current result
	}
	if ("`e(full)'" == "False"          &  "`reduced'"    != ""           & ///
	    "`reduced'"                     != "`e(model_i)'"     ) {
		if               abs(`reduced') >   `e(model_n)'  {
			di as err  "list index out of range"
			exit 7102
		}
		mata:         st_global("e(model_i)",strofreal(  `reduced' < 0    ? ///
			                                `e(model_n)'+`reduced' + 1    : ///
			                                             `reduced'           ))
	}
	if ("`e(full)'" == "False"                                )               {
		loc  block      "`e(fit_id)' `e(model_i)' `e(model_n)'" // requested
		cap  est  use                      "`e(reduced)'", number(`e(model_i)')
		if (_rc  |  "`e(fit_id)' `e(model_i)' `e(model_n)'"                 ///
		         != "`block'"                                     )           {
			_est unhold   `hold'					   // another fit
			di as err "`e(reduced)'.ster does not hold the blocks of this "	///
					  "model (it was overwritten or removed); re-estimate it"
			exit 498
		}
		_est drop         `hold'
		eret repost,       esample(`es')
	}
end

* Mata library ************
version 15.1
cap mata: st_local("v", clspl2_version())
if _rc {
	di as err "lclspl2.mlib 2.0.1 or later not found; install clspl2 from "	///
			  "SSC and type {bf:mata mlib index}"
	exit 3499
}

* Mata code ***************
version 15.1

loc RS        real scalar
loc RV        real colvector
loc RR        real rowvector
loc RM        real matrix
loc CR        class CLSPL2 rowvector

mata:
mata set matastrict on

`CR' _tmpinvl2(`RV' b_row, `RV' b_col, `RM' S, `RM' M, `RV' b_val,
			   `RS' i, `RS' j, `RS' zero_diagonal, `RS' exact, `RR' reduced,
			   `RS' symmetric, `RV' lb0, `RV' ub0, `RS' keep,
			   `RS' replace_value, `RS' slack_sign, `RS' r, `RM' Z,
			   `RS' rcond, `RS' tolerance, `RS' iteration_limit, `RS' final,
			   `RS' cond_tolerance, `RS' scale, `RS' sweep_limit, `RM' X,
			   `RM' replaced, `RS' sweeps)
{
	/*
		--
		models = `CR' _tmpinvl2(b_row, b_col, S, M, b_val, ..., X, replaced, n)
		                      -  -
		The TMPinv estimator of pytmpinv 5.0.0 on the CLSPL2 Mata class
		(α = 1). The full model is one AP (TM) fit with the bounds on the cells
		enforced exactly. The reduced model is estimated by block-coordinate
		(Gauss–Seidel) sweeps: each block is fitted to the totals minus the
		sums of the other blocks, with its known values and bounds, starting
		from the minimum-norm table of the totals (known cells inserted,
		clipped to the bounds), until the largest change of a cell is below
		tolerance·max|x| (tolerance if x = 0) or sweep_limit is reached. Unless
		keep = 1, the cells of a model whose bounded first step did not converge
		and the cells that violate their bounds by more than `tolerance` (after
		symmetrization) are set to replace_value and marked in `replaced`.

		returns: the (block) models (1 × k), X (m × p), replaced (m × p) and
		         the number of sweeps (missing in the full model)
	*/
	`RS' m, p, n, k, m_sub, p_sub, n_sweep, change, tl, rs, re, cs, ce,
	     mb, pb, n_b, kb, conv, bounded, nc, sh
	`RV' lb, ub, cells, vals, bs, lbs, ubs, rr, cc, inb, loc, ss_idx
	`RM' x_true, n_obs, x, x_rest, x_prev, Ms, blocks, lbm, ubm, M_diag
	`CR' models

	// (m), (p) Process the parameters, assert conformity and get dimensions
	if (rows(b_row) < 2 | rows(b_col) < 2) {
		errprintf("Minimum length for b_row and b_col is 2.\n")
		exit(198)
	}
	if (hasmissing(b_row) | hasmissing(b_col)) {
		errprintf("b_row and b_col must not contain inf or NaN.\n")
		exit(504)
	}
	m = rows(b_row) * i
	p = rows(b_col) * j
	n = m * p
	if (rows(S) & cols(S)) {
		if (rows(S) != rows(b_row) + rows(b_col)) {
			errprintf("S must have " + strofreal(rows(b_row) + rows(b_col))    +
			          " rows.\n")
			exit(503)
		}
		if (! all((S :== -1) :| (S :== 0) :| (S :== 1))                      |
		    max((colsum(abs(S)), 0)) > 1 | max((rowsum(abs(S)) \ 0)) > 1) {
			errprintf("S must be a zero-padded subset of ±I.\n")
			exit(198)
		}
	}
	if (rows(M) & cols(M)) {
		if (cols(M) != n) {
			errprintf("M must have exactly " + strofreal(n) + " columns.\n")
			exit(503)
		}
		if (rows(b_val) == 0) {
			errprintf("Both M and b_val must be defined.\n")
			exit(198)
		}
		if (hasmissing(b_val)) {
			errprintf("b_val must not contain inf or NaN.\n")
			exit(504)
		}
		if (rows(M) != rows(b_val)) {
			errprintf("M and b_val must have the same number of rows: "        +
			          strofreal(rows(M)) + " vs " + strofreal(rows(b_val))     +
			          ".\n")
			exit(503)
		}
	}
	// (bounds) One (low, high) pair per cell (. = an unbounded side)
	lb = rows(lb0) ? lb0 : J(1,1,.)
	ub = rows(ub0) ? ub0 : J(1,1,.)
	if (! (rows(lb) == 1 | rows(lb) == n) | ! (rows(ub) == 1 | rows(ub) == n)) {
		errprintf("Bounds length " + strofreal(max((rows(lb), rows(ub))))      +
		          " does not match number of variables " + strofreal(n)        +
		          ".\n")
		exit(503)
	}
	lb = rows(lb) == 1 ? J(n,1,lb) : lb
	ub = rows(ub) == 1 ? J(n,1,ub) : ub
	if (any((lb :< .) :& (ub :< .) :& (lb :> ub))) {
		errprintf("bounds must satisfy low ≤ high.\n")
		exit(198)
	}
	if (exact) {                                       // zero_diagonal='exact'
		for (k = 1; k <= min((m, p)); k++) {
			if ((lb[(k-1)*p+k] < . & lb[(k-1)*p+k] > 0)                        |
			    (ub[(k-1)*p+k] < . & ub[(k-1)*p+k] < 0)) {
				errprintf("zero_diagonal='exact' requires bounds that admit "  +
				          "0 on the diagonal.\n")
				exit(198)
			}
			lb[(k-1)*p+k] = 0
			ub[(k-1)*p+k] = 0
		}
	}
	bounded = any(lb :< .) | any(ub :< .)
	tl      = tolerance < . ? tolerance : sqrt(epsilon(1))
	replaced = J(m,p,0)

	// perform full estimation
	if (reduced[1] >= .) {
		models = CLSPL2(1)
		models[1].solve("ap", J(0,0,.), S, M,
		                b_row \ b_col \ (rows(b_val) ? b_val : J(0,1,.)),
		                m, p, i, j, zero_diagonal, r, Z, rcond, tolerance,
		                iteration_limit, final, cond_tolerance,
		                bounded ? lb : J(0,1,.), bounded ? ub : J(0,1,.),
		                slack_sign < . ? slack_sign : (rows(S) & cols(S)),
		                scale)
		X        = models[1].x
		replaced = J(m,p, substr(models[1].step1, 1, 13) == "not converged")
		sweeps   = .
	}

	// perform reduced estimation by block sweeps
	else {
		if (i != 1 | j != 1) {
			errprintf("Grouped totals (i, j > 1) are not supported in the "    +
			          "reduced model.\n")
			exit(198)
		}
		/* the residual-sign refinement (r > 1) builds the slacks of a block  */
		/* from the residuals of that block, which change between the block   */
		/* updates, so that the sweeps do not minimize a common objective (a  */
		/* 4x4 table with unit totals and a known unit diagonal, x >= 0,      */
		/* gave 0.625 on the diagonal with reduced(3 3) and r(2)); one block  */
		/* is the full model                                                  */
		if (r < . & r > 1 & (m > reduced[1] - 1 | p > reduced[2] - 1)) {
			errprintf("r > 1 (the residual-sign refinement) is not supported " +
			          "in the reduced model with more than one block; use "    +
			          "r(1) or the full model.\n")
			exit(198)
		}
		if (sweep_limit >= . | sweep_limit < 1                                 |
		    sweep_limit != trunc(sweep_limit)) {
			errprintf("sweep_limit must be a positive whole number.\n")
			exit(198)
		}
		m_sub = reduced[1] - 1
		p_sub = reduced[2] - 1
		if (zero_diagonal) {                           // as M rows, not by CLSP
			M_diag = J(min((m, p)), n, 0)
			for (k = 1; k <= min((m, p)); k++) M_diag[k, (k-1)*p+k] = 1
			M      = rows(M) & cols(M) ? M \ M_diag : M_diag
			b_val  = (rows(b_val) ? b_val \ J(min((m, p)),1,0)
			                      : J(min((m, p)),1,0))
		}
		// (cells), (vals) Cell and value of every model row, repeated cells
		// kept as separate rows; (x_true) their mean, used only as a start
		cells = J(0,1,.)
		vals  = J(0,1,.)
		if (rows(M) & cols(M)) {
			if (! (all((abs(M) :< 1e-8) :| (abs(M :- 1) :< 1e-8))            &
			       all(rowsum(abs(M :- 1) :< 1e-8) :== 1))) {
				errprintf("M must consist of rows of the identity matrix in "  +
				          "the reduced model.\n")
				exit(198)
			}
			cells = J(rows(M),1,.)
			for (k = 1; k <= rows(M); k++)
				cells[k] = selectindex(abs(M[k,.] :- 1) :< 1e-8)[1]
			vals  = b_val
		}
		n_obs  = J(m,p,0)
		x_true = J(m,p,0)
		for (k = 1; k <= rows(cells); k++) {
			rs = floor((cells[k] - 1) / p) + 1
			cs = mod(cells[k] - 1, p) + 1
			n_obs[rs,cs]  = n_obs[rs,cs]  + 1
			x_true[rs,cs] = x_true[rs,cs] + vals[k]
		}
		rr = cc = J(0,1,.)                             // no known cells
		if (rows(cells)) {
			rr = floor((cells :- 1) :/ p) :+ 1
			cc = mod(cells :- 1, p) :+ 1
		}
		if ((rows(S) & cols(S)) & any(S :!= 0))
			printf("{txt}note: User-provided S is ignored in the reduced "     +
			       "model.\n")
		// (lbm), (ubm) Bounds on the cells
		lbm = colshape(editmissing(lb, -maxdouble()), p)
		ubm = colshape(editmissing(ub,  maxdouble()), p)
		// (x) Start: the min-norm fit of the totals, the known values, bounds
		sh  = (sum(b_col) - sum(b_row)) / (m + p)      // LS shift of totals
		x   = ((b_row :+ sh) :/ p) * J(1,p,1)                               +
		      J(m,1,1) * ((b_col' :- sh) :/ m)                             :-
		      ((sum(b_row) + m * sh) / (m * p))        // an outer sum: Mata
		                                               // does not broadcast
		                                               // m × 1 with 1 × p
		for (rs = 1; rs <= m; rs++) {
			for (cs = 1; cs <= p; cs++) {
				if (n_obs[rs,cs]) x[rs,cs] = x_true[rs,cs] / n_obs[rs,cs]
			}
		}
		x   = rowmin((rowmax((colshape(x,1), colshape(lbm,1))),
		              colshape(ubm,1)))
		x   = colshape(x, p)
		blocks = J(0,4,.)
		for (rs = 1; rs <= m; rs = rs + m_sub) {
			for (cs = 1; cs <= p; cs = cs + p_sub) {
				blocks = blocks \ (rs, min((rs + m_sub - 1, m)),
				                   cs, min((cs + p_sub - 1, p)))
			}
		}
		n_b  = rows(blocks)
		conv = 0
		// (x) Block-coordinate (Gauss–Seidel) sweeps on the full problem
		for (n_sweep = 1; n_sweep <= sweep_limit; n_sweep++) {
			x_prev = x
			models = CLSPL2(n_b)
			for (kb = 1; kb <= n_b; kb++) {
				rs = blocks[kb,1]; re = blocks[kb,2]
				cs = blocks[kb,3]; ce = blocks[kb,4]
				mb = re - rs + 1;  pb = ce - cs + 1
				x_rest = x                             // other blocks
				x_rest[|rs,cs \ re,ce|] = J(mb,pb,0)
				bs = (b_row - rowsum(x_rest))[rs::re]                          \
				     (b_col - colsum(x_rest)')[cs::ce]
				Ms = J(0,0,.)
				if (rows(cells)) {
					inb = (rr :>= rs) :& (rr :<= re) :&
					      (cc :>= cs) :& (cc :<= ce)
					if (any(inb)) {                    // the original rows
						loc = select((rr :- rs) :* pb :+ (cc :- cs) :+ 1, inb)
						bs  = bs \ select(vals, inb)
						Ms  = I(mb * pb)[loc, .]
					}
				}
				lbs = colshape(lbm[|rs,cs \ re,ce|], 1)
				ubs = colshape(ubm[|rs,cs \ re,ce|], 1)
				models[kb].solve("ap", J(0,0,.), J(0,0,.), Ms, bs, mb, pb,
				                 1, 1, 0, r, Z, rcond, tolerance,
				                 iteration_limit, final, cond_tolerance,
				                 bounded ? lbs : J(0,1,.),
				                 bounded ? ubs : J(0,1,.), ., scale)
				x[|rs,cs \ re,ce|]        = models[kb].x
				replaced[|rs,cs \ re,ce|] = J(mb,pb,
				    substr(models[kb].step1, 1, 13) == "not converged")
			}
			change = max(abs(x - x_prev))
			/* relative to the table (1 if it is 0): with max(1, max|x|), a  */
			/* table in units of 1e-9 stopped after one sweep                */
			if (change < tl * (max(abs(x)) > 0 ? max(abs(x)) : 1)) {
				conv = 1
				break
			}
		}
		if (! conv) {
			n_sweep = sweep_limit
			printf("{txt}note: Reduced model: the block sweeps did not "       +
			       "converge in %g sweeps (max change %s); increase "         +
			       "sweep_limit.\n", n_sweep,
			       strtrim(strofreal(change, "%10.3e")))
		}
		X      = x
		sweeps = n_sweep
	}

	// enforce symmetry
	if (symmetric) {
		if (m != p) {
			errprintf("symmetric=True requires a square matrix (m == p).\n")
			exit(198)
		}
		X = 0.5 * (X + X')
	}

	// (replaced) Replace non-converged and out-of-bound values
	lbm = colshape(lb, p)
	ubm = colshape(ub, p)
	replaced = replaced :| ((lbm :< .) :& (X :< lbm :- tl))                   :|
	                       ((ubm :< .) :& (X :> ubm :+ tl))
	if (symmetric) replaced = replaced :| replaced'
	if (keep)      replaced = J(m,p,0)
	else {
		for (rs = 1; rs <= m; rs++) {
			for (cs = 1; cs <= p; cs++) {
				if (replaced[rs,cs]) X[rs,cs] = replace_value
			}
		}
	}
	return(models)
}

class CLSPL2 scalar _tmpinvl2_get(`CR' models, `RS' k)
{
	/*
		--
		CLSP = class CLSPL2 scalar _tmpinvl2_get(models, k)
		                      -  -
		the k-th (block) model (an element of a class array cannot be
		assigned in interactive Mata)

		returns: (models[k])                                             (1 x 1)
	*/
	return(models[k])
}
end
