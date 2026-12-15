(* A conditional equation for Put, on congruent stored trees, fails in the denotation. *)
From Stdlib Require Import FunctionalExtensionality.
From Domain Require Import Oracle.
From HO Require Import CondEq CallccKCond HOCallccKStore.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

Local Transparent ret_tree trigger.

(* a continuous function: bot below y, o elsewhere *)
Section Separate.

Variable P : DCPO.
Variable O : CPO.
Variable y : P.
Variable o : O.

Definition sep (z : P) : O := if oracle (z <= y) then bot else o.

Lemma sep_continuous : is_continuous (P1 := P) (P2 := O) sep.
Proof.
assert (Hm : is_monotonic (P1 := P) (P2 := O) sep).
{ intros z1 z2 Hle. unfold sep.
  destruct (oracle (z2 <= y)) as [H2 | H2].
  - destruct (oracle (z1 <= y)) as [H1 | H1]; [apply refl | ].
    elim H1. eapply trans; [exact Hle | exact H2].
  - destruct (oracle (z1 <= y)); [apply bot_least | apply refl]. }
apply (continuous_alt_implies_continuous sep Hm).
intros S Hd. exists (monotonic_directed _ _ Hm Hd).
unfold sep at 1. destruct (oracle (lub S Hd <= y)) as [H | H]; [apply bot_least | ].
destruct (lub_is_lub S Hd) as (Hub & Hleast).
assert (Hs : exists s, member S s /\ ~ s <= y).
{ destruct (oracle (exists s, member S s /\ ~ s <= y)) as [Hx | Hx]; [exact Hx | ].
  elim H. apply Hleast. intros s Hs.
  destruct (oracle (s <= y)) as [Hy | Hy]; [exact Hy | ].
  elim Hx. now exists s. }
destruct Hs as (s & Hs & Hsy).
destruct (lub_is_lub (fmap S sep) (monotonic_directed _ _ Hm Hd)) as (Hub' & _).
assert (E : sep s = o) by (unfold sep; destruct (oracle (s <= y)); tauto).
rewrite <- E. apply Hub'. now exists s.
Qed.

Definition sepC : CONT P O := @Build_CONT P O sep sep_continuous.

End Separate.

Section Counterexample.

Variable D : DCPO.
Variable d0 : D.

Local Abbreviation OUT := (Compat.itree OutSig D).
Local Abbreviation A2 := (sname + pop)%type.
Local Abbreviation GL2 := (GL12 sname pop (sGL D) pGL).
Local Abbreviation GB2 := (GB12 sname pop (sGB D) pGB).
Local Abbreviation ansA := (HOCallccKStore.ansA D).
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
Local Abbreviation toTC := (gfoldTC SA GL GB D).
Local Abbreviation ofT := (gas_tree SA GL GB D).
Local Abbreviation ED := (CONT_DCPO D TT).
Local Abbreviation R := (pob ansA TP).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation ccT := (CallccKGen.ccT D ansA A2 GL2 GB2).
Local Abbreviation ccC := (CallccKGen.ccC D ansA A2 GL2 GB2).
Local Abbreviation evs := (HOCallccKStore.evs D).
Local Abbreviation putK := (HOCallccKStore.putK D).
Local Abbreviation cccong := (cccong D ansA A2 GL2 GB2 (tauSO D)).

(* the stored function that returns its value, and its call/cc variant *)
Definition eRet : ED := ccomp toTC (fret ST D).

Definition cstK : CONT TT (CONT_DCPO KD TT) :=
@Build_CONT TT (CONT_DCPO KD TT) (cstC KD TT) (cstC_continuous KD TT).

Definition eCc : ED := ccomp toTC (ccomp ccC (ccomp cstK eRet)).

(* their trees are congruent, by equation (1) *)
Lemma eRet_eCc_cong (d : D) : cccong D (ofT (fonc eRet d)) (ofT (fonc eCc d)).
Proof.
change (cccong D (ofT (toT (pure ST D d)))
  (ofT (toT (ccT (cstC KD TT (toT (pure ST D d))))))).
rewrite !gas_of_tree.
apply condcong_sym. apply cccong_eq. apply cceq1. intro k. reflexivity.
Qed.

(* a return is not below an operation *)
Lemma ret_not_le_cc (h : CONT KD TT) : ~ pure ST D d0 <= ccT h.
Proof.
intro H.
apply (continuous_implies_monotonic _ (Root_continuous SA LT BT D)) in H.
unfold pure, ccT, trigger, ret_tree, vis in H.
rewrite !Root_NodeC in H.
apply lift_is_rev_monotonic in H.
destruct H as (Heq & _). discriminate Heq.
Qed.

Lemma eRet_not_le : ~ eRet <= eCc.
Proof.
intro H.
assert (H0 : fonc eRet d0 <= fonc eCc d0) by exact (H d0).
apply (continuous_implies_monotonic _ (cont (gunfoldTC SA GL GB D))) in H0.
change (ofT (toT (pure ST D d0)) <=
  ofT (toT (ccT (cstC KD TT (toT (pure ST D d0)))))) in H0.
rewrite !gas_of_tree in H0.
exact (ret_not_le_cc _ H0).
Qed.

(* an output tree that is not the least one *)
Lemma out_not_bot : pure OutSig D d0 <> bot.
Proof.
intro H.
assert (E := f_equal (Root (sA OutSig) (sL OutSig) (sB OutSig) D) H).
unfold pure, ret_tree in E. rewrite Root_NodeC, Root_bot in E. discriminate E.
Qed.

(* congruent stored trees, yet put of each has a different denotation *)
Theorem put_cond_unsound :
(forall d, cccong D (ofT (fonc eRet d)) (ofT (fonc eCc d))) /\
exists (m : PR) (kappa : CONT D R) (s : ED),
  evs (putK eRet m) kappa s <> evs (putK eCc m) kappa s.
Proof.
split; [exact eRet_eCc_cong | ].
set (X := sepC ED OUT eCc (pure OutSig D d0)).
exists (pure ST D d0), (cstC D R X), eRet.
unfold putK, HOCallccKStore.putK. rewrite !(evs_put_node D).
change (evs (pure ST D d0) (cstC D R X) eRet <>
  evs (pure ST D d0) (cstC D R X) eCc).
unfold evs, HOCallccKStore.evs.
rewrite !(HOCallccKStore.ev_pure D).
change (sep ED OUT eCc (pure OutSig D d0) eRet <>
  sep ED OUT eCc (pure OutSig D d0) eCc).
unfold sep.
destruct (oracle (eRet <= eCc)) as [H | _]; [exact (False_rect _ (eRet_not_le H)) | ].
destruct (oracle (eCc <= eCc)) as [_ | H]; [ | elim H; apply refl].
exact out_not_bot.
Qed.

End Counterexample.
