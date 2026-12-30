# Interaction trees with ordered arguments and responses

The Rocq development of the paper LMCS27.tex: interaction trees whose
operations have arguments and responses in DCPOs. The trees are the
solution of one system of domain equations, with one unknown for every
DCPO of values.

- `lib/`: the 27 files of the domain-theory library that `ho/` depends
  on (`domain`, `monad`, `state`, `prob`, `logic`).
  `lib/domain/Kleene.v`: fixed-point induction for one least fixed point
  (`ffix_ind`) and for two (`ffix_ind2`, `ffix_transfer`).
- `ho/` (79 files): the files below.

Domains.

- `TreeLib.v`: lifts (`lift_le_lift`); the strict extension of a
  continuous function (`sext`, `sext_continuous`); continuous functions
  from functions (`mkC`) and their composition (`ccomp`); the one-point
  and two-point discrete domains (`U`, `B2`).
- `SigmaSum.v`: the sum of a family of DCPOs is a DCPO (`SG_DCPO`).
- `SumCont.v`: continuous functions into and out of a sum
  (`sg_case_continuous`, `sgmap`); the elements of a sum over the two
  booleans, as a binary sum: injections (`sinl`, `sinr`, `sinlC`,
  `sinrC`), case analysis (`scase`, `scaseC`), their order, continuity
  and lubs (`sinl_le`, `sinr_le`, `sinl_not_le_sinr`,
  `scase_is_continuous`, `sinl_lub`, ...).

Domain equations.

- `EP.v`: embedding-projection pairs between DCPOs (`EP`); the
  embedding is the lower adjoint of the projection, reflects the order,
  preserves lubs and least elements; each half
  of a pair determines the other (`EP_equal`); identity and composition.
- `Limit.v`: the limit of a chain of pairs indexed by `nat`
  (`lim_DCPO`), its lubs level by level, and the pair from each level to
  the limit (`ep_lim`, `prj_ep_lim`, `ep_lim_compat`); every element of
  the limit is the lub of its levels (`approx_lub`); the one-point CPO
  (`UP`); the limit of a chain of CPOs is a CPO (`lim_CPO`).
- `Cone.v`: for a domain with pairs from every level of a chain that
  agree with the chain, the continuous functions between it and the
  limit (`down`, `up`); `down_up`, and `up_down` when every element is
  the lub of its round trips through the levels.
- `Adm.v`: a pair with a smaller round trip factors through one with a
  larger (`fac`, `fac_comp`); domain constructions (`ADM0`): a function
  from CPOs to DCPOs acting on embedding-projection pairs, preserving
  composition and lubs of round trips, and acting on continuous
  endofunctions (`endo`), preserving the identity (`endo_id`), monotone
  (`endo_mono`), and mapping the round trip of a pair to the round trip
  of its image (`endo_round`); their round trips increase with
  those of the pairs (`ar_round_le`); a fixed domain (`const_adm0`), the
  parameter (`par_adm0`); constructions with a least element (`PADM0`);
  function spaces (`fun_ep`, `fun_endo`, `fun_adm0`, `fun_padm0`).
- `AdmProd.v`: products, sums, lifting and sums of families of domain
  constructions (`prod_adm0`, `sum_adm0`, `lift_adm0`, `lift_padm0`,
  `fam_adm0`); `sum_adm0` is not used by the class of domain functors.
- `DomainFunctor.v`: two layers. Below, the domain constructions of
  `Adm.v` and `AdmProd.v` (`ADM0`, `PADM0`). Above, the class of domain
  functors by its six rules (`GF`, a predicate on `ADM0`): const, id,
  product, sum of a family, lifting, functions to a pointed one; the
  binary sum `sum_adm G1 G2` is the sum of the family indexed by `bool`
  (`true` on the left), with summands `sum_fam` and elements written
  with `sinl`, `sinr`, `scase` of `SumCont.v`; a domain functor
  (`ADM`) is a construction with a proof that it is in the class, and
  the pointed ones (`PADM`) have a least element; the rules as
  operations on `ADM` and `PADM` (`const_adm`, `par_adm`, `par_padm`,
  `prod_adm`, `sum_adm`, `lift_adm`, `lift_padm`, `fam_adm`, `fun_adm`,
  `fun_padm`); their action on objects, on embedding-projection
  pairs and on continuous endofunctions, rule by rule (`ob_prod`,
  `ar_prod`, `endo_prod`, ...); they preserve
  identities and composition (`GF_ar_id`, `GF_ar_comp`). All later
  files state their results for `ADM` and `PADM`.
  The theorems are stated for `ADM` and `PADM`, which contain the class.
- `SumFamily.v`: the sum of the family over the two booleans and the
  disjoint sum of the library (`SUM_DCPO`) are related by continuous
  inverse bijections (`sum_is_family`).
- `ProdFamily.v`: the product of a family of DCPOs is a DCPO
  (`FP_DCPO`), and a CPO for a family of CPOs (`FP_CPO`); the binary
  product and the product of the family over the two booleans are
  related by continuous inverse bijections (`prod_is_family`).
- `DomEqGen.v`: the solution of X = F X for any F on CPOs acting on
  embedding-projection pairs that preserves composition and lubs of
  round trips (`gT`); `gfold_unfold`, `gunfold_fold`.
- `DomEqCanon.v`: for every CPO `X` and every pair `beta` from `F X`
  to `X`, a pair from the solution to `X` that commutes with the
  isomorphism and `beta` (`iota`, `iota_alg`); canonicity: for an
  action `Fd` of `F` on continuous endofunctions with the three laws,
  the identity of the solution is the least fixed point of
  `delta h = fold o Fd h o unfold` (`canonicity`).
- `CanonUnique.v`: a CPO `X` with a pair `beta` from `F X` to `X`,
  whose identity is the least fixed point of its own `delta`, is in
  continuous bijection with the solution (`canonical_unique`).

- `LocalCont.v`: locally continuous functors of one unknown, acting on
  pairs of functions in opposite directions: identities, composition, continuity (`Fa_id`, `Fa_comp`,
  `Fa_cont`); a pair is mapped to a pair (`lc_ep`); the limit is a
  solution (`lcT`, `lc_fold_unfold`, `lc_unfold_fold`); the identity of
  the limit is the least fixed point of delta (`lc_canonicity`).
- `LocalContEx.v`: two locally continuous functors, with their limits and
  canonicity: X = (D + nat * X) lifted, whose action does not depend on
  the second function (`lact2`, `listT`, `list_canonicity`), with the
  uniqueness of its fold (`list_rec_exists`, `list_rec_unique`); X = [X -> X]
  lifted, whose action maps up k to up (f o k o g) (`fact`, `funT`,
  `fun_canonicity`).
- `RuleFunctor.v`: the functors of one unknown built by the six rules, with
  their action on pairs of functions (`lconst`, `lvar`, `lprod`, `lsum`,
  `llift`, `lfun`); they are locally continuous, hence the solution and its
  canonicity (`ruleT`, `rule_canonicity`); the two functors above built by
  the rules (`listR`, `funR`).

- `TreeEq.v`: the solution of X = G X for a pointed domain functor `G`
  (`solT`, `sfoldC`, `sunfoldC`).
- `Canonicity.v`: for every pointed domain functor, the identity of the
  solution is the least fixed point of `sdelta` (`sol_canonical`); the
  iterates of `sdelta` from the least function are the round trips
  through the levels, and every element is their lub (`sdelta_iter`,
  `sdelta_iter_lub`); another solution with the same property is in
  continuous bijection with it (`sol_canonical_unique`); for the
  equation X = (D + nat * X) lifted, delta on the three forms and its
  iterates (`list_delta_bot`, `list_delta_inl`, `list_delta_inr`,
  `list_iter_inr`).

Systems of domain equations.

- `SysAdm.v`: domain constructions of a family of CPOs indexed by a
  type `I` (`SADM0`): the action on families of embedding-projection
  pairs (`sar`) and on families of continuous endofunctions (`sact`),
  with the same laws as `ADM0`; a fixed domain, the unknown of index
  `j`, products, lifting, sums of families, function spaces, and a
  construction on one CPO applied to the unknown of index `j`
  (`sconst0`, `sproj0`, `sprod0`, `slift0`, `sfam0`, `sfun0`, `sat0`).
- `SysEqGen.v`: the solution of a system X i = F X i (`sT`), with fold
  and unfold at every index (`sfold_unfold`, `sunfold_fold`);
  canonicity: the identities are the least fixed point of `sdelta`
  (`sys_canonical`); `sys_least` allows, at each index, a function
  above its `sdelta` or above the identity; the iterates of `sdelta`
  (`siter_lub`).
- `SysFunctor.v`: the class of domain functors of a family, by its
  rules (`SGF`, `SADM`, `PSADM`); for one pointed domain functor per
  index, the solution `ST` with `Sfold`, `Sunfold`
  (`sys_fold_unfold`, `sys_unfold_fold`) and canonicity
  (`sys_delta_id`, `sys_delta_least`, `sys_delta_least_at`,
  `sys_iter_lub`).
- `SysProduct.v`: the product of a family of CPOs, one CPO (`PI_CPO`),
  with its factors (`pi_at`); a system is one equation on the product
  of its unknowns: the product `SP` of the solutions is in continuous
  bijection with `F` applied to it (`Pfold`, `Punfold`,
  `prod_fold_unfold`, `prod_unfold_fold`), the solutions of the system
  are its factors (`factor`), and canonicity holds on `SP`
  (`prod_delta_id`, `prod_delta_least`).
- `SysUnique.v`: a solution of a system whose identities are below every
  fixed point of its delta is in continuous bijection with the solution,
  at every index (`sys_unique`) and on the products (`prod_unique`).
- `SysMix.v`: one action of the functors on two families of continuous
  functions in opposite directions (`smix`; `amix` for one unknown), with
  identities and composition (`smix_id`, `smix_comp`); the action on
  embedding-projection pairs and the action on families `h` are its two
  uses (`smix_emb`, `smix_prj`, `smix_act`); every functor built by the
  rules has it (`sgf_mix`, `gf_mix`).
- `SysExamples.v`: trees with a forest of subtrees.

Trees.

- `NTreeEq.v`: the trees over a signature whose arguments and
  responses are domain functors of the family of the trees: one
  unknown for every DCPO of values, and one equation
  X_D = (D + sum over a of L_a(X) * [B_a(X) -> X_D]) lifted for every
  `D` (`NT`); the arguments and responses do not depend on the values
  (`NL`, `NB`); the least tree, returns and operation nodes (`tbot`,
  `tret`, `tnode`) and their unfoldings; fixed arguments or responses
  as functors (`cst`).
- `NTreeBase.v`: a tree is the least tree, a return or an operation
  node (`tree_cases`); the three cases are distinct, returns and nodes
  are injective (`ret_inj`, `node_inj`); the order on trees
  (`tree_le`, `ret_le`, `node_le`); the fold into a CPO, a least fixed
  point (`tfold`), with its equations; the identity is the least fixed
  point of the copy step (`copy_id`), from the canonicity of the
  system applied to the copies at all DCPOs of values.
- `NTreeIface.v`: the fold is the only strict continuous function with
  its equations (`tfold_unique`); fusion (`tfold_fusion`); bisimilar
  trees are equal (`tree_bisim_eq`).
- `NTreeExamples.v`: an effect signature is a signature with constant
  functors (`eff_arg`, `eff_res`); a store of trees: the arguments of
  `Put` and the responses of `Get` are the trees themselves
  (`put_arg`, `get_res`, `put`, `get`, `run`).

Interaction trees over a signature.

- `ITreeSig.v`: the labels and the responses of a signature, for given
  DCPOs of arguments and responses (`LabF`, `Lab`, `Pos`, `sgC`,
  `sgextC`, `lret`, `lop`).
- `ITree.v`: interaction trees over a signature whose arguments and
  responses are domain functors of the family of the trees (`IT`, the
  trees of `NTreeEq.v`), with values in any DCPO. The root label (`Root`) and
  the subtrees (`Kid`) of a tree, continuous; the node with a label and
  continuous subtrees (`Node`, `NodeC`; `Root_Node`, `Kid_Node`); every
  tree with a root is the node of its subtrees (`root_Node`); two
  continuous functions on trees that agree on the least tree, and on
  each node when they agree on its subtrees, are equal (`tree_eq_ind`);
  bisimilar trees are equal (`bisim_eq`); the fold by labels
  (`fold`, `fold_root`, `fold_Node`, `fold_least`, `fold_unique`,
  `fold_fusion`); return (`ret_tree`), operation nodes (`vis`),
  `trigger`, bind (`bindC`, continuous in the tree;
  `bind_continuous_f`, continuous in the function); the monad laws
  (`bind_strict`, `bind_ret_l`, `bind_ret_r`, `bind_assoc`).
- `Free.v`: the interpretation in any monad of the library (`MONAD`, in
  `lib/monad/Monad.v`, from DCPOs to CPOs), given a continuous
  interpretation of each operation (`interp`); it is strict, preserves
  return and bind, and maps each trigger to the interpretation of its
  operation (`interp_strict`, `interp_ret`, `interp_bind`,
  `interp_trigger`); it is the only such function (`interp_unique`).
- `ITMonad.v`: the interaction trees form a monad (`ITM`); the
  interpretation is a strict continuous monad morphism (`interp_mor`)
  and the only one that interprets the operations as given
  (`ITM_free`); on an operation node it is the operation, then the
  subtrees (`interp_mor_vis`).
- `Cong.v`: program equivalence in any `MONAD` (congruence generated
  by equations, closed under bind and lubs; soundness for morphisms,
  `cong_sound`). `ITCong.v`: on the interaction trees
  (`it_cong_sound`).
- `ITCoprod.v`: morphisms from the trees that agree on triggers are
  equal (`mmor_eq_on_triggers`); the trees over a signature
  whose operations are a sum are the coproduct (`COPRODUCT`) of the
  trees over each part, with its arguments and responses fixed
  (`it_coproduct`); for two effect signatures, `eff_coproduct`.
- `Compat.v`: signatures (`SIG`: operations, with functors `sLf`,
  `sBf` for arguments and responses; `sL`, `sB` are these functors at
  the trees; `esig` for an effect signature) and the interaction trees
  under the names of the paper (`itree`, `pure`, `fbind`, `fbot`,
  `trig`).
  `Sets.v`: programs returning elements of sets (`sret`, `sbind`).
- `Cases.v`: a tree over a signature is undefined, a return or an
  operation node (`itree_cases`); the three cases are distinct; returns
  and operation nodes are injective (`pure_injective`, `impureC_name`,
  `impureC_injective`); the induction principle with these three cases
  (`itree_eq_ind`).
- `ITBisim.v`: bisimilar trees over a signature are equal
  (`it_bisim_eq`).
- `ITFold.v`: the fold on the trees over a signature, by returns and
  operation nodes (`itfold`), with its equations and its uniqueness
  (`itfold_unique`); bind and the interpretation are folds
  (`bind_is_fold`, `interp_is_fold`).
- `Cost.v`: the cost domain [0,inf] (`KV`), the fair mix of two costs
  (`mixK`) and the continuation monad on costs (`KM`).
- `Prob.v`: the Probability signature, with one operation, the choice
  with probability p (`ProbSig`); its predicate transformer, for
  observations with a continuous mix: the mix of the postcondition at
  true and at false (`choose_op`). It relies on `lib/domain/Below.v`
  (the elements of a CPO below a given element form a CPO) and
  `lib/domain/UnitInterval.v` (the unit interval `UI`, as the costs
  below 1, and its mix `ui_mix`).
- `ObsChange.v`: change of observations along a strict continuous
  function phi: if the predicate transformers of the operations commute
  with phi, so do the weakest preconditions of all trees (`dowp_obs`);
  the instance for State (`swp_obs`); the function from the truth values
  to a CPO that maps true to a given element c (`of_truthC`); from
  total correctness to c (`dowp_of_truth`), and to c as a lower bound
  (`dowp_of_truth_lower`, and `swp_of_truth_lower` for State).
- `StateK.v`: the continuation monad whose results are functions of
  the state, into the state transformer over the continuation monad
  (`toSm`) and back (`fromS`, `toS_fromS`); an interpretation into this
  continuation monad gives weakest preconditions with the state
  (`opS`, `dowp_S`).
- `Retry.v`: a task of n steps is retried until a coin flip says it
  succeeded. The task is a loop over State (`task`): it terminates,
  with truth values, by the total-correctness loop rule (`task_total`);
  by the change of observations, a lower bound for all observations
  (`task_lower`); by the upper-bound rule, an upper bound
  (`task_upper`). The program is a forever loop with a break, over
  call/cc, State and the coin (`retry`): it is congruent to the task
  followed by a while loop (`retry_cong`); a tree over State has the
  same weakest precondition over the whole signature (`kwp_inj`); the
  two loop rules on the while loop (`loop_lower`, `loop_upper`); the
  program succeeds with probability 1 (`retry_succeeds`) and flips the
  coin 2 times on average (`retry_attempts`).

State and the logic.

- `DState.v`: a state transformer whose states form a DCPO, over any
  monad (`DSM`); with the continuation monad, the state and continuation
  monad `DSN`: a computation is a continuous function of the initial
  state; the monad laws; reading and writing the state (`dget`,
  `dput`); a set of states as a discrete DCPO, and conversions to and
  from functions on the set (`toSet`, `ofSet`).
- `DStateWp.v`: weakest preconditions in `DSN` (`dstate_wp`), with the
  rules for the undefined computation, return, bind and monotonicity.
- `DITWp.v`: weakest preconditions for the trees over any signature,
  given a continuous interpretation of each operation into `DSN`
  (`dowp`), with the rules for the least tree, return, trigger, bind,
  an operation node followed by a continuation (`dowp_vis`),
  monotonicity, continuity and equivalent programs (`dowp_cong`).
- `DITHoare.v`: Hoare triples for the trees, for every effect: partial
  correctness (`phoare`, observations in `liberal_truth_CPO`) and total
  correctness (`thoare`, in `truth_CPO`); the rules for consequence,
  return, an operation, bind, conditional and the while loop of the
  library (`phoare_while` with an invariant; `thoare_while` with an
  invariant and a continuous variant into the discrete natural numbers).
- `DITWhile.v`: while loops that pass a value from a set (`whileV`,
  `whileV_unfold`), for every effect. For every CPO of observations,
  the weakest precondition of the loop is the least fixed point of one
  round (`wstep`, `wpw_whileV`, `wstep_least_fixpoint`, `wp_whileV`),
  with an upper-bound rule (`whileV_upper`) and a lower-bound rule
  (`whileV_lower`). Instances: partial correctness with an invariant
  (`phoare_whileV`, from the upper bound), and total correctness with an
  invariant and a continuous variant on values and states
  (`thoare_whileV`, from the lower bound).
- `OneState.v`: the continuation monad into the state transformer over it
  with one state (`to1m`); every interpretation into the continuation
  monad gives the weakest precondition with one state (`dobs_one`,
  `dowp_one`).
- `StateItree.v`: the State effect, with states given by a domain
  construction (`state_sig`; `state_effect` for a fixed domain of
  states); its five equations and their soundness (`state_eqn_sound`,
  `state_cong_sound`); its interpretation in the state transformer
  (`state_hd`) and its soundness (`state_interp_sound`).
- `StateWp.v`: `dowp` for State (`swp`), with its rules (`swp_fget`,
  `swp_fput`, `swp_fbind`) and equivalent programs (`swp_cong`).
- `State.v`: total correctness (`towp`, `tohoare`), and with
  postconditions on sets (`twp`, `thoare`).
- `PartialState.v`: partial correctness (`lwp`, `lhoare`,
  `lhoare_inclusive`), and with postconditions on sets (`spost`,
  `shoare`).

Higher-order effects: the argument or response domains of an operation
may be built on the solution itself.

- `DomEqUseG.v`: a signature given by domain functors of one unknown,
  applied to the trees with values in `D` (`GFL`, `GFB`, `GSigT`); the
  trees with values in `D` (`GT`) are the stored trees themselves;
  fold, the free monad property,
  the coproduct, program equivalence and the rules of `dowp` at this
  signature (`G_fold`, `G_free`, `G_coproduct`, `G_cong_sound`,
  `G_dowp`); programs can be least fixed points in `GT`
  (`GT_fix_eq`).
- `DomEqSum.v`: for the sum of two signatures, the trees are the
  coproduct of the trees over each, with its arguments and responses
  fixed (`sum_coproduct`); an
  interpretation of each gives one of the sum (`sum_hd`, `sum_interp`,
  `sum_interp_left`, `sum_interp_right`), and it is the only one
  (`sum_interp_unique`).
- `CondEq.v`: for any monad, conditional equations (`CEQ`), whose
  premises are pairs of computations; an equation is one without premises
  (`plain`). The congruence they generate (`condcong`), its soundness for an
  interpretation that satisfies them (`condcong_sound`), and its agreement
  with `Cong.v` for equations (`mcong_condcong`, `condcong_mcong`).
- `HOCommon.v`: constant continuous functions (`cstC`); print events
  (`OutSig`, `print`).
- `HOStore.v`: the sum of two effects: a store that holds a program
  (State whose states are the programs: `Get` returns the stored
  program, `Put` stores one) and output (`OPrint`). Each has its
  interpretation (`st_hd`, `ou_hd`) in the state transformer over output
  trees, the store being the state (`SMO`); `runM` is their pair
  (`sum_interp`), and `run` runs a program from a store, with its
  equations; storing a program and running the stored one
  (`put_run_stored`); Landin's knot is undefined from every store
  (`knot_undefined`); the order of the solution is not equality
  (`T_not_eq_order`).
- `HOStoreWp.v`: the store study by the logic, for any values and any
  effect of a print, the store being the state: the store and output
  are interpreted separately (`st_opM`, `ou_opM`) and paired (`st_op`);
  rules for `Get`, `Put`, `OPrint` (`wpS_get`, `wpS_put`, `wpS_print`);
  storing then running a program (`wp_put_run_stored`); Landin's knot
  gives the least value (`wp_knot`); with costs, the knot printing at
  each round costs infinity (`cost_pknot`).
- `HOSyracuse.v`: the invariant rule of `dowp`, by fixed-point induction
  on the fold (`inv_dowp`); Syracuse through Landin's knot: a program
  stored in the store prints the Syracuse sequence of a number, stores
  the next number and runs the stored program; its partial correctness
  (`syracuse_knot`).
- `HOSyracuseCong.v`: Syracuse through the knot is congruent to a
  recursive loop (`sknot_rloop`), by three equations of State and an
  equation between State and output (`sy_eqn`), which the interpretation
  of the logic satisfies (`sy_eqn_sound`); the stored tree is run
  through the approximations of the identity (`cstep`, `cstep_fix`,
  `eknot_round`); the loop inherits partial correctness (`rloop_one`).
- `CallccK.v`: in the continuation monad, `abort` (`abortC`), the escape
  d |-> abort (k d) (`abortk`) and call/cc, F k k (`cont_callcck`); a
  body that ignores k is unchanged (`cont_callcck_const`), a body that
  ends with the escape is unchanged (`cont_callcck_esc`); bind after an
  abort is the abort (`cont_abort_bind`); a body that aborts with k d makes
  call/cc return d (`cont_callcck_abort`); this call/cc and the one whose
  argument takes an escape function are definable from each other
  (`cont_callcc_from_callcck`, `cont_callcck_from_callcc`); call/cc is continuous in its
  argument (`cont_callcck_continuous`), so it is an element of the
  continuation monad with results Cont_V D and values [D -> V]
  (`callcc_elem`).
- `CallccKGen.v`: the signature of call/cc (`Callcc` takes a function from
  continuations to programs, `Abort` a result) summed with any
  signature; the denotation `ev`; `Callcc` is `cont_callcck`
  (`ev_callcc_classical`, `ev_callcc_bind`); `evM` equals `ev` and is
  unique (`evM_ev`, `evM_unique`); the congruence of equations 1 and 2
  and its soundness (`cc_cong_sound`).
- `CallccKSem.v`: `ev` with `Callcc` interpreted by any continuous S
  (`evM_S_ev`); soundness of equations 1 and 2 when S satisfies them
  (`cc_cong_S_sound`).
- `CallccKMove.v`: equations 1 and 2 do not derive move
  (`move_not_derivable`), in a model whose call/cc satisfies them but is
  not call/cc (`SCm_not_callcc`).
- `HOCallccK.v`: the instance with output; an early exit (`ev_example`,
  `run_example`); weakest preconditions (`cwp_ret`, `cwp_bind`,
  `cwp_print`, `cwp_callcc`, `cwp_abort`).
- `HOCallccKStore.v`: the instance with a store that holds an escape
  function d |-> abort (k d), and output; the loop without recursion
  (`loop_prog_out`).
- `CallccKWhile.v`: for call/cc with any other effect, a forever loop
  that runs b1, then a test, then b2, and is left by a abort to the
  continuation of call/cc when the test returns false (`midloop`,
  `outer_at`), is congruent to b1 followed by a while loop with the same
  test and body b2 then b1 (`midloop_cong`, by equation 2), through the
  rolling rule of least fixed points (`ffix_roll`); with a boolean test
  and the break at the start (`brkloop`, `brkloop_at`), it is congruent
  to a while loop (`brkloop_cong`); the denotations are equal
  (`ev_transfer_mid`, `ev_transfer`); triples (`choare`), the rules of
  consequence, sequence and while, and the rules for the forever loops
  (`choare_midloop`, `choare_brkloop`); the same for total correctness
  (`choare_tot_midloop`, `choare_tot_brkloop`); the while rules are
  derived from those of `DITWhile.v`, through `OneState.v`.
- `CallccKDeep.v`: an induction principle on trees that goes inside the
  bodies of call/cc (`deep_ind`); the deep copy is the identity, by the
  canonicity of the system at one index (`sys_delta_least_at`).
- `CallccKComplete.v`, `CallccKOps.v`: a congruence with a rule for the
  bodies of call/cc and equations 2 to 5; it is complete, alone and with
  any other operations (`cc_iff_ev`, `ccO_iff_ev`); equation 5 cannot be
  dropped (`C_not_derivable`).
- `CallccKNat.v`, `CallccKCapt.v`: variants of the equations, and which
  ones completeness needs.
- `CallccKNested.v`: equations 1 and 2 do not derive the collapse of two
  nested call/cc (`nested_not_derivable`).
- `CallccKExamplesComplete.v`: the examples of equation 2 in the complete
  congruence.
- `CallccKCond.v`: equations 1 to 5 of call/cc and its conditional
  equation, congruent bodies giving congruent call/cc (`ccbody`); they hold
  in the denotation (`cceqs_sound`, `ccbody_sound`); the congruence
  (`cccong`), its soundness, the normal form of every tree (`cccong_normal`)
  and completeness (`cccong_iff_ev`).
- `ContEmbed.v`: every monad M embeds in the continuation monad with results
  in M A, by binding to the continuation (`emb`); an interpretation of trees
  in M thus gives generic effects in that continuation monad (`tau_of`), whose
  denotation is the embedding of the interpretation (`interp_tau_of`).
- `CallccKExamplesCond.v`: the early exit and the loop with a break are
  congruent in it too (`exit_cccong`, `midloop_cccong`), since the
  congruence of equations 1 and 2 is contained in it (`cc_cong_cccong`).
- `PutCondUnsound.v`: a conditional equation for Put, on congruent stored
  trees, fails in the denotation: two congruent stored trees give different
  denotations (`put_cond_unsound`).
- `WpCond.v`: congruent trees have the same weakest preconditions, for
  generic effects that satisfy the conditional equations (`dowp_condcong`); with
  call/cc, they satisfy the same triples (`choare_cccong`,
  `choare_tot_cccong`).
- `HOCallccKStoreCond.v`: the loop with a stored escape function is
  congruent to its output, by completeness (`loop_cong`,
  `loop_forget_cong`).

Build: Rocq 9.3.0 and Stdlib 9.2.0 (for instance installed with opam).
If the Stdlib is not installed where Rocq finds it, add the line
`-Q <path to the Stdlib>/theories Stdlib` to `_CoqProject`. Then:

    rocq makefile -f _CoqProject -o Makefile
    make -j4

Nothing is admitted. The axioms are those of classical logic
(`classic`), propositional and functional extensionality, proof
irrelevance, constructive indefinite description and `eq_rect_eq`;
the examples with costs also use the axioms of the Stdlib reals.
