From Stdlib Require Import FunctionalExtensionality PropExtensionality Arith.
From HO Require Export HOStoreWp PartialState DomainFunctor.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* an invariant gives the least observation, by fixed-point induction on the fold *)
Section Invariant.

Variable V : CPO.
Variable St : DCPO.
Variable F : SIG.
Variable op : forall a, CONT (sL F a) (DSN V St (sB F a)).
Variable D : DCPO.
Variable Q : CONT (DSt St D) V.
Variable Inv : itree F D -> St -> Prop.

Local Abbreviation A := (sA F).
Local Abbreviation L := (sL F).
Local Abbreviation B := (sB F).
Local Abbreviation PR := (itree F D).
Local Abbreviation SM := (DSN V St).
Local Abbreviation SMD := (functor SM D).
Local Abbreviation NQ := (CONT (QD V (DSt St D)) V).
Local Abbreviation NQD := (CONT_DCPO (QD V (DSt St D)) V).
Local Abbreviation GA := (ga A L B SM op D D (retM SM D)).
Local Abbreviation FS := (fold_step A L B D SMD GA
  (ga_cont_k A L B SM op D D (retM SM D))
  (ga_cont_l A L B SM op D D (retM SM D))).
Local Abbreviation TC := (PR).
Local Abbreviation YC := (SMD).

(* the observation of t from s, for an approximation phi of the fold *)
Local Abbreviation ev := (fun (phi : CONT PR SMD) (t : PR) (s : St) =>
  fonc (fonc (fonc phi t : CONT St (N V (DSt St D))) s : NQ) Q).

(* a return satisfying the invariant has the least observation *)
Hypothesis inv_ret : forall x s, Inv (pure F D x) s -> fonc Q (x, s) = bot.

(* an operation keeps the invariant *)
Hypothesis inv_node : forall (a : A) (u : L a) (k : CONT (B a) PR) (s : St),
  Inv (impureC F D a u k) s ->
  forall R : CONT (DSt St (B a)) V,
  (forall b s', Inv (fonc k b) s' -> fonc R (b, s') = bot) ->
  dstate_wp V St (B a) (fonc (op a) u) R s = bot.

Lemma ev_continuous (t : PR) (s : St) :
is_continuous (P1 := CONT_DCPO PR SMD) (P2 := V) (fun phi => ev phi t s).
Proof.
exact (comp_is_continuous (P1 := CONT_DCPO PR SMD) (P2 := NQD) (P3 := V)
  (fun c : NQ => fonc c Q)
  (fun phi : CONT PR SMD =>
     fonc (fonc phi t : CONT St (N V (DSt St D))) s)
  (eval_at_continuous (QD V (DSt St D)) V Q)
  (comp_is_continuous (P1 := CONT_DCPO PR SMD)
     (P2 := CONT_DCPO St (N V (DSt St D))) (P3 := NQD)
     (fun y : CONT St (N V (DSt St D)) => fonc y s)
     (fun phi : CONT PR SMD => fonc phi t)
     (eval_at_continuous St (N V (DSt St D)) s)
     (eval_at_continuous PR SMD t))).
Qed.

Lemma inv_step (phi : CONT PR SMD) :
(forall t s, Inv t s -> ev phi t s = bot) ->
forall t s, Inv t s -> ev (FS phi) t s = bot.
Proof.
intros IH t s HI.
change (fonc (fonc (step_fun A L B D SMD GA phi t
  : CONT St (N V (DSt St D))) s : NQ) Q = bot).
unfold step_fun, gs. cbn [fst snd].
destruct (itree_cases F D t) as [-> | [(x & ->) | (a & u & k & ->)]].
- rewrite Root_fbot. reflexivity.
- rewrite Root_pure. exact (inv_ret x s HI).
- rewrite Root_impureC.
  change (dstate_wp V St D
    (bind (DSN V St) (B a) D (fonc (op a) u)
       (ccomp (kids A L B D SMD phi (impureC F D a u k)) (sgC A B a)))
    Q s = bot).
  rewrite dstate_wp_bind.
  apply (inv_node a u k s HI).
  intros b s' HI'.
  rewrite dstate_post_apply.
  change (ev phi (Kid A L B D (impureC F D a u k) (sg A (fun a => B a) a b)) s' = bot).
  rewrite (Kid_impureC F D a u k b).
  exact (IH (fonc k b) s' HI').
Qed.

Theorem inv_dowp (t : PR) (s : St) :
Inv t s -> dowp V St A L B op D t Q s = bot.
Proof.
intro HI.
change (ev (ffix (X := CONT_CPO TC YC) FS) t s = bot).
revert t s HI.
apply (ffix_ind (X := CONT_CPO TC YC) FS
  (fun phi => forall t s, Inv t s -> ev phi t s = bot)).
- apply continuous_implies_monotonic. apply fold_step_continuous.
- apply (admissible_forall (X := CONT_DCPO PR SMD)
    (fun t phi => forall s, Inv t s -> ev phi t s = bot)).
  intro t.
  apply (admissible_forall (X := CONT_DCPO PR SMD)
    (fun s phi => Inv t s -> ev phi t s = bot)).
  intros s S Hd H HI.
  apply (admissible_eq_bot (X := CONT_DCPO PR SMD) (Y := V)
    (fun phi => ev phi t s) (ev_continuous t s) S Hd).
  intros x Hx. exact (H x Hx HI).
- intros t s HI. reflexivity.
- exact inv_step.
Qed.

End Invariant.

(* Syracuse through Landin's knot: State whose states are a tree and a number, and output *)
Section SyracuseKnot.

Local Abbreviation SN := (prod_adm par_adm (const_adm (discrete_DCPO nat))).
Local Abbreviation stGLs := (stGL SN).
Local Abbreviation stGBs := (stGB SN).
Local Abbreviation SA := (sname + oop)%type.
Local Abbreviation GL := (GL12 sname oop stGLs ouGL).
Local Abbreviation GB := (GB12 sname oop stGBs ouGB).
Local Abbreviation TP := (T12 sname oop stGLs stGBs ouGL ouGB U).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation St := (ob SN TP).
Local Abbreviation ST := (GSigT SA GL GB U).
Local Abbreviation PR := (Compat.itree ST U).
Local Abbreviation LS := (GSL SA GL TP).
Local Abbreviation BS := (GSB SA GB TP).
Local Abbreviation toT := (gof_tree SA GL GB U).
Local Abbreviation ofT := (gas_tree SA GL GB U).
Local Abbreviation ofTC := (gunfoldTC SA GL GB U).

(* reading and writing the state, and printing *)
Definition kget (k : CONT St PR) : PR := impureC ST U (inl Get) tt k.
Definition kput (st : St) (m : PR) : PR :=
impureC ST U (inl Put) st (cstC U PR m).
Definition kprint (n : nat) (m : PR) : PR :=
impureC ST U (inr OPrint) n (cstC U PR m).

(* the tree that reads the stored tree and runs it *)
Definition fstC : CONT St TT :=
@Build_CONT St TT fst (fst_is_continuous TT (discrete_DCPO nat)).

Definition srun : PR := kget (ccomp ofTC fstC).

(* after printing n: stop at 1, otherwise store the next number and run the stored tree *)
Definition scont (p : TT) (n : nat) : PR :=
if Nat.eqb n 1 then pure ST U tt else kput (p, syr n) srun.

Lemma scont_continuous (n : nat) :
is_continuous (P1 := TT) (P2 := PR) (fun p => kprint n (scont p n)).
Proof.
unfold scont. destruct (Nat.eqb n 1).
- apply (cst_is_continuous (P1 := TT) (P2 := PR)).
- unfold kprint.
  apply (comp_is_continuous (P1 := TT) (P2 := PR) (P3 := PR)
    (fun m => impureC ST U (inr OPrint) n (cstC U PR m))
    (fun p => kput (p, syr n) srun)).
  + exact (comp_is_continuous (P1 := PR) (P2 := CONT_DCPO U PR) (P3 := PR)
      (impureC ST U (inr OPrint) n) (cstC U PR)
      (impureC_continuous_k ST U (inr OPrint) n) (cstC_continuous U PR)).
  + unfold kput.
    exact (comp_is_continuous (P1 := TT) (P2 := St) (P3 := PR)
      (fun st => impureC ST U (inl Put) st (cstC U PR srun))
      (fun p => (p, syr n))
      (impureC_continuous_u ST U (inl Put) (cstC U PR srun))
      (@is_continuous_pair_fst TT (discrete_DCPO nat) (syr n))).
Qed.

Lemma sbody_k_continuous :
is_continuous (P1 := St) (P2 := PR)
  (fun st : TT * nat => kprint (snd st) (scont (fst st) (snd st))).
Proof.
apply (argwise_continuous (A := TT) (B := discrete_DCPO nat) (C := PR)
  (fun st : TT * nat => kprint (snd st) (scont (fst st) (snd st)))).
- intro p. exact (from_discrete_cont (fun n => kprint n (scont p n))).
- intro n. exact (scont_continuous n).
Qed.

Definition sbodyK : CONT St PR :=
@Build_CONT St PR (fun st : TT * nat => kprint (snd st) (scont (fst st) (snd st)))
  sbody_k_continuous.

(* the body: read the number, print it, and go on *)
Definition sbody : PR := kget sbodyK.
Definition sloop : TT := toT sbody.

(* from n: store the body with n, and run the stored tree *)
Definition sknot (n : nat) : PR := kput (sloop, n) srun.

(* the State operations, and a print that leaves the observation unchanged *)
Local Abbreviation SMS := (DSN LT St).

Definition sy_st (a : sname) : CONT (LS (inl a)) (SMS (BS (inl a))) :=
sdop LT SN TP a.

Definition sy_ou (a : oop) : CONT (LS (inr a)) (SMS (BS (inr a))) :=
match a as a' return CONT (LS (inr a')) (SMS (BS (inr a'))) with
| OPrint => cstC (discrete_DCPO nat) (SMS U) (ret SMS U tt)
end.

Definition sy_op : forall a : SA, CONT (LS a) (SMS (BS a)) :=
sum_hd sname oop stGLs stGBs ouGL ouGB U SMS sy_st sy_ou.

(* weakest liberal precondition *)
Definition swlp (m : PR) (Q : CONT (DSt St U) LT) (s : St) : Prop :=
dowp LT St SA LS BS sy_op U m Q s.

(* the postcondition: the number is 1 *)
Lemma q1_continuous :
is_continuous (P1 := DSt St U) (P2 := LT)
  (fun xs : U * (TT * nat) => snd (snd xs) = 1).
Proof.
exact (comp_is_continuous (P1 := DSt St U) (P2 := St) (P3 := LT)
  (fun st : TT * nat => snd st = 1) snd
  (comp_is_continuous (P1 := St) (P2 := discrete_DCPO nat) (P3 := LT)
     (fun n : nat => n = 1) snd
     (from_discrete_cont (fun n : nat => (n = 1 : LT)))
     (snd_is_continuous TT (discrete_DCPO nat)))
  (snd_is_continuous U St)).
Qed.

Definition Q1 : CONT (DSt St U) LT :=
@Build_CONT (DSt St U) LT (fun xs : U * (TT * nat) => snd (snd xs) = 1)
  q1_continuous.

(* the invariant: the knot, or the stored body and one of the trees it runs *)
Definition sinv (t : PR) (st : St) : Prop :=
(exists n, t = sknot n) \/
(fst st = sloop /\
 (t = srun \/ t = sbody \/ t = kprint (snd st) (scont sloop (snd st)) \/
  t = scont sloop (snd st))).

Lemma sinv_ret (x : U) (st : St) : sinv (pure ST U x) st -> fonc Q1 (x, st) = bot.
Proof.
destruct st as [p n].
intros [(m & E) | (Ep & [E | [E | [E | E]]])];
  try (exfalso; exact (pure_not_impureC ST U x _ _ _ E)).
cbn [snd] in E. unfold scont in E.
destruct (Nat.eqb n 1) eqn:Hn.
- apply Nat.eqb_eq in Hn. subst n.
  change ((1 = 1) = True). apply propositional_extensionality. tauto.
- exfalso. exact (pure_not_impureC ST U x _ _ _ E).
Qed.

Lemma sinv_node (a : SA) (u : LS a) (k : CONT (BS a) PR) (st : St) :
sinv (impureC ST U a u k) st ->
forall R : CONT (DSt St (BS a)) LT,
(forall b s', sinv (fonc k b) s' -> fonc R (b, s') = bot) ->
dstate_wp LT St (BS a) (fonc (sy_op a) u) R st = bot.
Proof.
destruct st as [p n].
intros HI R HR.
destruct HI as [(m & E) | (Ep & [E | [E | [E | E]]])];
  cbn [fst snd] in *.
- unfold sknot, kput in E.
  assert (Ea := impureC_name ST U _ _ _ _ _ _ E). subst a.
  destruct (impureC_injective ST U _ _ _ _ _ E) as [Eu Ek]. subst u k.
  apply (HR tt (sloop, m)). right. split; [reflexivity | now left].
- subst p. unfold srun, kget in E.
  assert (Ea := impureC_name ST U _ _ _ _ _ _ E). subst a.
  destruct (impureC_injective ST U _ _ _ _ _ E) as [Eu Ek]. subst u k.
  apply (HR (sloop, n) (sloop, n)).
  right. split; [reflexivity | ].
  right. left. cbn [fonc ccomp fstC fst]. unfold sloop.
  exact (gas_of_tree SA GL GB U sbody).
- subst p. unfold sbody, kget in E.
  assert (Ea := impureC_name ST U _ _ _ _ _ _ E). subst a.
  destruct (impureC_injective ST U _ _ _ _ _ E) as [Eu Ek]. subst u k.
  apply (HR (sloop, n) (sloop, n)).
  right. split; [reflexivity | ]. right. right. left. reflexivity.
- subst p. unfold kprint in E.
  assert (Ea := impureC_name ST U _ _ _ _ _ _ E). subst a.
  destruct (impureC_injective ST U _ _ _ _ _ E) as [Eu Ek]. subst u k.
  apply (HR tt (sloop, n)).
  right. split; [reflexivity | ]. right. right. right. reflexivity.
- subst p. unfold scont in E.
  destruct (Nat.eqb n 1) eqn:Hn.
  + exfalso. exact (pure_not_impureC ST U tt _ _ _ (eq_sym E)).
  + unfold kput in E.
    assert (Ea := impureC_name ST U _ _ _ _ _ _ E). subst a.
    destruct (impureC_injective ST U _ _ _ _ _ E) as [Eu Ek]. subst u k.
    apply (HR tt (sloop, syr n)). right. split; [reflexivity | now left].
Qed.

(* if Syracuse through the knot terminates, the number is 1 *)
Theorem syracuse_knot (n : nat) (s : St) : swlp (sknot n) Q1 s.
Proof.
assert (E := inv_dowp LT St ST sy_op U Q1 sinv sinv_ret sinv_node
  (sknot n) s (or_introl (ex_intro _ n eq_refl))).
assert (E' : swlp (sknot n) Q1 s = True) by exact E.
rewrite E'. exact I.
Qed.

End SyracuseKnot.
