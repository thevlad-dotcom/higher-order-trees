(* Call/cc with other operations: a complete congruence, and why it needs (C). *)
From Stdlib Require Import FunctionalExtensionality.
From HO Require Import CallccKGen CallccKDeep CallccKComplete.

Unset Implicit Arguments.

Section Ops.

Variable D : DCPO.
Variable ansA : PADM.
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL D ansA) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB D) GB2).
Local Abbreviation TP := (T12 ccop A2 (ccGL D ansA) (ccGB D) GL2 GB2 D).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB D).
Local Abbreviation PR := (Compat.itree ST D).
Local Abbreviation LT := (GSL SA GL TP).
Local Abbreviation BT := (GSB SA GB TP).
Local Abbreviation toT := (gof_tree SA GL GB D).
Local Abbreviation ofT := (gas_tree SA GL GB D).
Local Abbreviation toTC := (gfoldTC SA GL GB D).
Local Abbreviation R := (pob ansA TP).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation HD := (CONT_DCPO KD TT).
Local Abbreviation TM := (G_monad SA GL GB D).
Local Abbreviation NR := (CallccKGen.NR D ansA A2 GL2 GB2).
Local Abbreviation ccT := (CallccKGen.ccT D ansA A2 GL2 GB2).
Local Abbreviation thrk := (CallccKGen.thrk D ansA A2 GL2 GB2).
Local Abbreviation abortK := (CallccKGen.abortK D ansA A2 GL2 GB2).
Local Abbreviation abortKC := (CallccKGen.abortKC D ansA A2 GL2 GB2).
Local Abbreviation emptyK := (CallccKGen.emptyK D ansA A2 GL2 GB2).

Local Abbreviation tauT := (forall a : A2, CONT (LT (inr a)) (NR (BT (inr a)))).

Section WithTau.

Variable tauE : tauT.

Local Abbreviation tauAp := (CallccKGen.tauAp D ansA A2 GL2 GB2 tauE).
Local Abbreviation ev := (CallccKGen.ev D ansA A2 GL2 GB2 tauE).
Local Abbreviation evT := (CallccKGen.evT D ansA A2 GL2 GB2 tauE).
Local Abbreviation evC := (CallccKGen.evC D ansA A2 GL2 GB2 tauE).
Local Abbreviation evM := (CallccKGen.evM D ansA A2 GL2 GB2 tauE).
Local Abbreviation evM_ext := (CallccKGen.evM_ext D ansA A2 GL2 GB2 tauE).
Local Abbreviation evM_ev_at := (CallccKGen.evM_ev_at D ansA A2 GL2 GB2 tauE).

(* the congruence of call/cc, with (C) for each other operation *)
Inductive ccO : forall E : DCPO, TM E -> TM E -> Prop :=
| ccO_eq2 : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT (fbind m (thrk k))) ->
    ccO D (ccT h) m
| ccO_capt : forall (h : CONT KD TT) (c : CONT D R),
    ccO D (fbind (ccT h) (thrk c)) (fbind (ofT (fonc h c)) (thrk c))
| ccO_abort_bot : ccO D (abortK (@bot R)) (fbot ST D)
| ccO_op : forall (a : A2) (u : LT (inr a)) (f : CONT (BT (inr a)) R),
    ccO D (impureC ST D (inr a) u (ccomp abortKC f)) (abortK (tauAp a u f))
| ccO_body : forall h h' : CONT KD TT,
    (forall k, ccO D (ofT (fonc h k)) (ofT (fonc h' k))) ->
    ccO D (ccT h) (ccT h')
| ccO_refl : forall E m, ccO E m m
| ccO_sym : forall E m1 m2, ccO E m1 m2 -> ccO E m2 m1
| ccO_trans : forall E m1 m2 m3, ccO E m1 m2 -> ccO E m2 m3 -> ccO E m1 m3
| ccO_bind : forall (E F : DCPO) (m1 m2 : TM E) (f1 f2 : CONT E (TM F)),
    ccO E m1 m2 -> (forall x, ccO F (fonc f1 x) (fonc f2 x)) ->
    ccO F (bind TM E F m1 f1) (bind TM E F m2 f2)
| ccO_lub : forall (E : DCPO) (S1 S2 : Setof (TM E))
    (Hd1 : is_directed (P := TM E) S1) (Hd2 : is_directed (P := TM E) S2)
    (Rel : TM E -> TM E -> Prop),
    (forall m m', Rel m m' -> ccO E m m') ->
    (forall m1, member S1 m1 -> exists m2, member S2 m2 /\ Rel m1 m2) ->
    (forall m2, member S2 m2 -> exists m1, member S1 m1 /\ Rel m2 m1) ->
    ccO E (lub (d := TM E) S1 Hd1) (lub (d := TM E) S2 Hd2).

(* the results of the subtrees of a node that aborts f b *)
Lemma evkE_abort (a : A2) (f : CONT (BT (inr a)) R) (kappa : CONT D R) :
CallccKGen.evkE D ansA A2 GL2 GB2 tauE a (ccomp abortKC f) kappa = f.
Proof.
apply CONT_equal. extensionality b.
exact (CallccKGen.ev_abort_node D ansA A2 GL2 GB2 tauE (fonc f b) emptyK kappa).
Qed.

Theorem ccO_sound (E : DCPO) (m1 m2 : TM E) :
ccO E m1 m2 -> evM E m1 = evM E m2.
Proof.
intro H.
induction H as [h m Hh | h c | | a u f | h h' _ IH | E m | E m1 m2 _ IH |
  E m1 m2 m3 _ IH1 _ IH2 | E F m1 m2 f1 f2 _ IHm _ IHf |
  E S1 S2 Hd1 Hd2 Rel _ IH H1 H2].
- exact (ccb_sound D ansA A2 GL2 GB2 tauE D _ _ (ccb_eq2 D ansA A2 GL2 GB2 h m Hh)).
- exact (ccb_sound D ansA A2 GL2 GB2 tauE D _ _ (ccb_capt D ansA A2 GL2 GB2 h c)).
- exact (ccb_sound D ansA A2 GL2 GB2 tauE D _ _ (ccb_abort_bot D ansA A2 GL2 GB2)).
- apply evM_ext. intro kappa.
  rewrite (CallccKGen.ev_E_node D ansA A2 GL2 GB2 tauE), evkE_abort.
  unfold CallccKGen.abortK.
  rewrite (CallccKGen.ev_abort_node D ansA A2 GL2 GB2 tauE). reflexivity.
- apply evM_ext. intro kappa.
  rewrite !(ev_ccT D ansA A2 GL2 GB2 tauE), <- !(ev_ofT D ansA A2 GL2 GB2 tauE),
    <- !evM_ev_at.
  now rewrite IH.
- reflexivity.
- now symmetry.
- now transitivity (evM E m2).
- etransitivity; [apply (@mmor_bind _ _ evM E F m1 f1) | ].
  etransitivity; [ | symmetry; apply (@mmor_bind _ _ evM E F m2 f2)].
  rewrite IHm. f_equal. apply CONT_equal. cbn. extensionality x. apply IHf.
- destruct (@mmor_continuous _ _ evM E _ Hd1) as (Hd1' & Heq1).
  destruct (@mmor_continuous _ _ evM E _ Hd2) as (Hd2' & Heq2).
  etransitivity; [exact Heq1 | ].
  etransitivity; [ | symmetry; exact Heq2].
  apply lub_eq.
  apply set_equal; intro x; split; intro Hx.
  + destruct Hx as (y & Hy & Heq); subst.
    destruct (H1 _ Hy) as (m2 & Hm2 & Hr).
    exists m2. split; [exact Hm2 | ]. now rewrite (IH _ _ Hr).
  + destruct Hx as (y & Hy & Heq); subst.
    destruct (H2 _ Hy) as (m1 & Hm1 & Hr).
    exists m1. split; [exact Hm1 | ]. now rewrite (IH _ _ Hr).
Qed.

Local Abbreviation cc := ccO.

Lemma ccO_fbind (E F : DCPO) (m1 m2 : Compat.itree ST E)
(f1 f2 : CONT E (Compat.itree ST F)) :
cc E m1 m2 -> (forall x, cc F (fonc f1 x) (fonc f2 x)) ->
cc F (fbind m1 f1) (fbind m2 f2).
Proof.
exact (ccO_bind E F m1 m2 f1 f2).
Qed.

Lemma ev_cont_m (c : CONT D R) :
is_continuous (P1 := PR) (P2 := R) (fun m => ev m c).
Proof.
exact (comp_is_continuous (P1 := PR) (P2 := TT) (P3 := R)
  (fun t => fonc (fonc evC t) c) toT
  (comp_is_continuous (P1 := TT) (P2 := CONT_DCPO KD R) (P3 := R)
     (fun y : CONT KD R => fonc y c) (fonc evC)
     (eval_at_continuous KD R c) (cont evC))
  (cont toTC)).
Qed.

(* the key lemma: a program followed by abort to c aborts with its result at c *)
Definition SthrO (m : PR) : Prop :=
forall c : CONT D R, cc D (fbind m (thrk c)) (abortK (ev m c)).

Lemma SthrO_adm : admissible (X := PR) SthrO.
Proof.
intros S Hd H c.
destruct (@fbind_is_continuous_fst ST D D (thrk c) S Hd) as (Hd1 & E1).
destruct (comp_is_continuous (P1 := PR) (P2 := R) (P3 := PR) abortK
  (fun m => ev m c) (cont abortKC) (ev_cont_m c) S Hd) as (Hd2 & E2).
assert (E2' : abortK (ev (lub S Hd) c) = lub _ Hd2) by exact E2.
rewrite E1, E2'.
apply (ccO_lub D _ _ Hd1 Hd2 (cc D)); [exact (fun m m' H => H) | | ].
- intros y (m & Hm & ->). exists (abortK (ev m c)).
  split; [exists m; split; [exact Hm | reflexivity] | exact (H m Hm c)].
- intros y (m & Hm & ->). exists (fbind m (thrk c)).
  split; [exists m; split; [exact Hm | reflexivity] | ].
  apply ccO_sym. exact (H m Hm c).
Qed.

Theorem SthrO_all (m : PR) : SthrO m.
Proof.
apply (deep_ind_PR D ansA A2 GL2 GB2 SthrO SthrO_adm).
- intro c. rewrite fbind_fbot.
  rewrite (CallccKGen.ev_fbot D ansA A2 GL2 GB2 tauE).
  apply ccO_sym. apply ccO_abort_bot.
- intros x c. rewrite fbind_pure,
    (CallccKGen.ev_pure D ansA A2 GL2 GB2 tauE).
  apply ccO_refl.
- intros h k Hh Hk c.
  rewrite (CallccKGen.ev_callcc D ansA A2 GL2 GB2 tauE).
  set (c' := CallccKGen.evk D ansA A2 GL2 GB2 tauE k c).
  rewrite (CallccKGen.callccK_ccT D ansA A2 GL2 GB2), fbind_assoc.
  apply (ccO_trans D _ (fbind (ccT h) (thrk c'))).
  { apply ccO_fbind; [apply ccO_refl | ]. intro d. exact (Hk d c). }
  apply (ccO_trans D _ (fbind (ofT (fonc h c')) (thrk c'))).
  { apply ccO_capt. }
  rewrite <- (ev_ofT D ansA A2 GL2 GB2 tauE). exact (Hh c' c').
- intros o k c.
  rewrite fbind_impureC,
    (CallccKGen.ev_abort_node D ansA A2 GL2 GB2 tauE).
  unfold CallccKGen.abortK.
  assert (Et : forall k1 : CONT (BT (inl Abort)) PR,
    impureC ST D (inl Abort) o k1 = impureC ST D (inl Abort) o emptyK).
  { intro k1. f_equal. apply CONT_equal. extensionality z. destruct z. }
  rewrite Et. apply ccO_refl.
- intros a u k Hk c.
  rewrite fbind_impureC, (CallccKGen.ev_E_node D ansA A2 GL2 GB2 tauE).
  set (f := CallccKGen.evkE D ansA A2 GL2 GB2 tauE a k c).
  apply (ccO_trans D _ (impureC ST D (inr a) u (ccomp abortKC f))); [ | apply ccO_op].
  rewrite !(CallccKGen.impureC_trig D ansA A2 GL2 GB2 D (inr a) u).
  apply ccO_fbind; [apply ccO_refl | ]. intro b. exact (Hk b c).
Qed.

Lemma nbodyO_cont (m : PR) :
is_continuous (P1 := KD) (P2 := TT) (fun k => toT (abortK (ev m k))).
Proof.
exact (comp_is_continuous (P1 := KD) (P2 := R) (P3 := TT)
  (fun o => toT (abortK o)) (fun k => ev m k)
  (CallccKGen.thr_continuous D ansA A2 GL2 GB2)
  (cont (fonc evC (toT m) : CONT KD R))).
Qed.

Definition nbodyO (m : PR) : CONT KD TT :=
@Build_CONT KD TT (fun k => toT (abortK (ev m k))) (nbodyO_cont m).

Lemma ebodyO_cont (m : PR) :
is_continuous (P1 := KD) (P2 := TT) (fun k => toT (fbind m (thrk k))).
Proof.
exact (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := TT) toT
  (fun k => fbind m (thrk k)) (cont toTC)
  (comp_is_continuous (P1 := KD) (P2 := CONT_DCPO D PR) (P3 := PR)
     (fun f => fbind m f) thrk (@fbind_is_continuous_snd ST D D m)
     (ccomp_continuous_arg D R PR abortKC))).
Qed.

Definition ebodyO (m : PR) : CONT KD TT :=
@Build_CONT KD TT (fun k => toT (fbind m (thrk k))) (ebodyO_cont m).

(* every program is congruent to its normal form *)
Theorem ccO_normal (m : PR) : cc D m (ccT (nbodyO m)).
Proof.
apply (ccO_trans D _ (ccT (ebodyO m))).
- apply ccO_sym. apply ccO_eq2. intro k. reflexivity.
- apply ccO_body. intro k. cbn. rewrite !gas_of_tree. apply SthrO_all.
Qed.

(* completeness with other operations *)
Theorem ccO_iff_ev (m1 m2 : PR) :
cc D m1 m2 <-> forall kappa, ev m1 kappa = ev m2 kappa.
Proof.
split.
- intros H kappa. rewrite <- !evM_ev_at. now rewrite (ccO_sound D m1 m2 H).
- intro H.
  assert (E : nbodyO m1 = nbodyO m2).
  { apply CONT_equal. extensionality k. cbn. now rewrite H. }
  apply (ccO_trans D _ (ccT (nbodyO m1))); [apply ccO_normal | ].
  rewrite E. apply ccO_sym. apply ccO_normal.
Qed.

End WithTau.

(* without (C): call/cc's congruence with the move equation, for any tau *)
Inductive ccM : forall E : DCPO, TM E -> TM E -> Prop :=
| ccM_eq2 : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT (fbind m (thrk k))) ->
    ccM D (ccT h) m
| ccM_capt : forall (h : CONT KD TT) (c : CONT D R),
    ccM D (fbind (ccT h) (thrk c)) (fbind (ofT (fonc h c)) (thrk c))
| ccM_abort_bot : ccM D (abortK (@bot R)) (fbot ST D)
| ccM_move : forall (a : A2) (u : LT (inr a)) (h1 : CONT KD TT)
    (G : CONT (BT (inr a)) HD) (g2 : CONT (BT (inr a)) PR)
    (gk : CONT D R -> CONT (BT (inr a)) PR),
    (forall k, fonc h1 k = toT (impureC ST D (inr a) u (gk k))) ->
    (forall k y, fonc (gk k) y = ofT (fonc (fonc G y) k)) ->
    (forall y, fonc g2 y = ccT (fonc G y)) ->
    ccM D (ccT h1) (impureC ST D (inr a) u g2)
| ccM_body : forall h h' : CONT KD TT,
    (forall k, ccM D (ofT (fonc h k)) (ofT (fonc h' k))) ->
    ccM D (ccT h) (ccT h')
| ccM_refl : forall E m, ccM E m m
| ccM_sym : forall E m1 m2, ccM E m1 m2 -> ccM E m2 m1
| ccM_trans : forall E m1 m2 m3, ccM E m1 m2 -> ccM E m2 m3 -> ccM E m1 m3
| ccM_bind : forall (E F : DCPO) (m1 m2 : TM E) (f1 f2 : CONT E (TM F)),
    ccM E m1 m2 -> (forall x, ccM F (fonc f1 x) (fonc f2 x)) ->
    ccM F (bind TM E F m1 f1) (bind TM E F m2 f2)
| ccM_lub : forall (E : DCPO) (S1 S2 : Setof (TM E))
    (Hd1 : is_directed (P := TM E) S1) (Hd2 : is_directed (P := TM E) S2)
    (Rel : TM E -> TM E -> Prop),
    (forall m m', Rel m m' -> ccM E m m') ->
    (forall m1, member S1 m1 -> exists m2, member S2 m2 /\ Rel m1 m2) ->
    (forall m2, member S2 m2 -> exists m1, member S1 m1 /\ Rel m2 m1) ->
    ccM E (lub (d := TM E) S1 Hd1) (lub (d := TM E) S2 Hd2).

(* it is sound for every interpretation of the other operations *)
Theorem ccM_sound (tauE : tauT) (E : DCPO) (m1 m2 : TM E) :
ccM E m1 m2 ->
CallccKGen.evM D ansA A2 GL2 GB2 tauE E m1 =
CallccKGen.evM D ansA A2 GL2 GB2 tauE E m2.
Proof.
intro H.
induction H as [h m Hh | h c | | a u h1 G g2 gk H1 Hg Hg2 | h h' _ IH | E m |
  E m1 m2 _ IH | E m1 m2 m3 _ IH1 _ IH2 | E F m1 m2 f1 f2 _ IHm _ IHf |
  E S1 S2 Hd1 Hd2 Rel _ IH H1 H2].
- exact (ccb_sound D ansA A2 GL2 GB2 tauE D _ _ (ccb_eq2 D ansA A2 GL2 GB2 h m Hh)).
- exact (ccb_sound D ansA A2 GL2 GB2 tauE D _ _ (ccb_capt D ansA A2 GL2 GB2 h c)).
- exact (ccb_sound D ansA A2 GL2 GB2 tauE D _ _ (ccb_abort_bot D ansA A2 GL2 GB2)).
- apply (CallccKGen.evM_ext D ansA A2 GL2 GB2 tauE). intro kappa.
  rewrite (ev_ccT D ansA A2 GL2 GB2 tauE), H1.
  change (CallccKGen.ev D ansA A2 GL2 GB2 tauE
      (impureC ST D (inr a) u (gk kappa)) kappa =
    CallccKGen.ev D ansA A2 GL2 GB2 tauE (impureC ST D (inr a) u g2) kappa).
  rewrite !(CallccKGen.ev_E_node D ansA A2 GL2 GB2 tauE). f_equal.
  apply CONT_equal. extensionality y.
  change (CallccKGen.ev D ansA A2 GL2 GB2 tauE (fonc (gk kappa) y) kappa =
    CallccKGen.ev D ansA A2 GL2 GB2 tauE (fonc g2 y) kappa).
  rewrite Hg, Hg2, (ev_ofT D ansA A2 GL2 GB2 tauE), (ev_ccT D ansA A2 GL2 GB2 tauE).
  reflexivity.
- apply (CallccKGen.evM_ext D ansA A2 GL2 GB2 tauE). intro kappa.
  rewrite !(ev_ccT D ansA A2 GL2 GB2 tauE), <- !(ev_ofT D ansA A2 GL2 GB2 tauE),
    <- !(CallccKGen.evM_ev_at D ansA A2 GL2 GB2 tauE).
  now rewrite IH.
- reflexivity.
- now symmetry.
- now transitivity (CallccKGen.evM D ansA A2 GL2 GB2 tauE E m2).
- etransitivity;
    [apply (@mmor_bind _ _ (CallccKGen.evM D ansA A2 GL2 GB2 tauE) E F m1 f1) | ].
  etransitivity;
    [ | symmetry; apply (@mmor_bind _ _ (CallccKGen.evM D ansA A2 GL2 GB2 tauE) E F m2 f2)].
  rewrite IHm. f_equal. apply CONT_equal. cbn. extensionality x. apply IHf.
- destruct (@mmor_continuous _ _ (CallccKGen.evM D ansA A2 GL2 GB2 tauE) E _ Hd1)
    as (Hd1' & Heq1).
  destruct (@mmor_continuous _ _ (CallccKGen.evM D ansA A2 GL2 GB2 tauE) E _ Hd2)
    as (Hd2' & Heq2).
  etransitivity; [exact Heq1 | ].
  etransitivity; [ | symmetry; exact Heq2].
  apply lub_eq.
  apply set_equal; intro x; split; intro Hx.
  + destruct Hx as (y & Hy & Heq); subst.
    destruct (H1 _ Hy) as (m2 & Hm2 & Hr).
    exists m2. split; [exact Hm2 | ]. now rewrite (IH _ _ Hr).
  + destruct Hx as (y & Hy & Heq); subst.
    destruct (H2 _ Hy) as (m1 & Hm1 & Hr).
    exists m1. split; [exact Hm1 | ]. now rewrite (IH _ _ Hr).
Qed.

(* (C) for tauE cannot be derived when another tauE' differs on it *)
Theorem C_not_derivable (tauE tauE' : tauT) (a : A2) (u : LT (inr a))
(f : CONT (BT (inr a)) R) :
CallccKGen.tauAp D ansA A2 GL2 GB2 tauE' a u f <>
CallccKGen.tauAp D ansA A2 GL2 GB2 tauE a u f ->
(forall kappa,
  CallccKGen.ev D ansA A2 GL2 GB2 tauE
    (impureC ST D (inr a) u (ccomp abortKC f)) kappa =
  CallccKGen.ev D ansA A2 GL2 GB2 tauE
    (abortK (CallccKGen.tauAp D ansA A2 GL2 GB2 tauE a u f)) kappa) /\
~ ccM D (impureC ST D (inr a) u (ccomp abortKC f))
    (abortK (CallccKGen.tauAp D ansA A2 GL2 GB2 tauE a u f)).
Proof.
intro Hne. split.
- apply (proj1 (ccO_iff_ev tauE _ _)). apply ccO_op.
- intro H.
  assert (E := ccM_sound tauE' D _ _ H).
  apply (f_equal (fun c : CONT KD R => fonc c (cstC D R (@bot R)))) in E.
  rewrite !(CallccKGen.evM_ev_at D ansA A2 GL2 GB2 tauE') in E.
  rewrite (CallccKGen.ev_E_node D ansA A2 GL2 GB2 tauE'),
    (evkE_abort tauE') in E.
  unfold CallccKGen.abortK in E.
  rewrite (CallccKGen.ev_abort_node D ansA A2 GL2 GB2 tauE') in E.
  exact (Hne E).
Qed.

End Ops.
