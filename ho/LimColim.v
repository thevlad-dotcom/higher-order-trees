From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export DomEqCanon.

Unset Implicit Arguments.

(* the limit of a chain is the limit of its projections *)
Section LimitOfProjections.

Variable Dn : nat -> DCPO.
Variable pn : forall n, EP (Dn n) (Dn (S n)).
Variable C : DCPO.
Variable f : forall n, CONT C (Dn n).

(* the functions from C commute with the projections *)
Hypothesis f_compat : forall n c,
  fonc (prj (pn n)) (fonc (f (S n)) c) = fonc (f n) c.

Local Abbreviation L := (lim_DCPO Dn pn).

Definition lim_med_fun (c : C) : L :=
{| th := fun n => fonc (f n) c; th_coh := fun n => f_compat n c |}.

Lemma lim_med_continuous : is_continuous (P1 := C) (P2 := L) lim_med_fun.
Proof.
apply (lim_cont_crit Dn pn). intro n. exact (cont (f n)).
Qed.

(* the mediating function *)
Definition lim_med : CONT C L :=
@Build_CONT C L lim_med_fun lim_med_continuous.

Lemma lim_med_at (n : nat) (c : C) :
fonc (atC Dn pn n) (fonc lim_med c) = fonc (f n) c.
Proof.
reflexivity.
Qed.

Lemma lim_med_unique (g : CONT C L) :
(forall n c, fonc (atC Dn pn n) (fonc g c) = fonc (f n) c) -> g = lim_med.
Proof.
intro H. apply CONT_equal. extensionality c.
apply lim_equal. intro n. exact (H n c).
Qed.

End LimitOfProjections.

(* the functions from the limit commute with the projections *)
Lemma at_compat (Dn : nat -> DCPO) (pn : forall n, EP (Dn n) (Dn (S n)))
(n : nat) (t : lim_DCPO Dn pn) :
fonc (prj (pn n)) (fonc (atC Dn pn (S n)) t) = fonc (atC Dn pn n) t.
Proof.
exact (th_coh Dn pn t n).
Qed.

(* there is exactly one mediating function: the limit is a limit *)
Theorem lim_is_limit (Dn : nat -> DCPO) (pn : forall n, EP (Dn n) (Dn (S n)))
(C : DCPO) (f : forall n, CONT C (Dn n)) :
(forall n c, fonc (prj (pn n)) (fonc (f (S n)) c) = fonc (f n) c) ->
exists g : CONT C (lim_DCPO Dn pn),
  (forall n c, fonc (atC Dn pn n) (fonc g c) = fonc (f n) c) /\
  forall g' : CONT C (lim_DCPO Dn pn),
    (forall n c, fonc (atC Dn pn n) (fonc g' c) = fonc (f n) c) -> g' = g.
Proof.
intro Hf. exists (lim_med Dn pn C f Hf). split.
- exact (lim_med_at Dn pn C f Hf).
- exact (lim_med_unique Dn pn C f Hf).
Qed.

(* the limit of a chain is the colimit of its pairs *)
Section ColimitOfPairs.

Variable Dn : nat -> DCPO.
Variable pn : forall n, EP (Dn n) (Dn (S n)).
Variable E : DCPO.
Variable r : forall n, EP (Dn n) E.

Hypothesis r_compat : forall n,
  ep_comp (Dn n) (Dn (S n)) E (pn n) (r (S n)) = r n.

Local Abbreviation L := (lim_DCPO Dn pn).
Local Abbreviation q n := (ep_lim Dn pn n).

Lemma q_lub (t : L) :
is_lub (fun y => exists n, y = fonc (emb (q n)) (fonc (prj (q n)) t)) t.
Proof.
apply (is_lub_ext (approx Dn pn t)); [ | apply approx_lub].
intro y. unfold approx.
split; intros (n & Hn); exists n; rewrite Hn;
  [rewrite (prj_ep_lim Dn pn) | rewrite (prj_ep_lim Dn pn)]; reflexivity.
Qed.

Lemma med_unique (m : EP L E) :
(forall n, ep_comp (Dn n) L E (q n) m = r n) -> m = med Dn pn E r r_compat.
Proof.
intro H. apply EP_equal.
apply (cone_agree Dn pn L (fun n => q n) (ep_lim_compat Dn pn) E).
- exact q_lub.
- intros n x.
  transitivity (fonc (emb (r n)) x).
  + exact (f_equal (fun p => fonc (emb p) x) (H n)).
  + symmetry.
    exact (f_equal (fun p => fonc (emb p) x) (med_comp Dn pn E r r_compat n)).
Qed.

End ColimitOfPairs.

(* there is exactly one mediating pair: the limit is a colimit *)
Theorem lim_is_colimit (Dn : nat -> DCPO)
(pn : forall n, EP (Dn n) (Dn (S n))) (E : DCPO) (r : forall n, EP (Dn n) E) :
(forall n, ep_comp (Dn n) (Dn (S n)) E (pn n) (r (S n)) = r n) ->
exists m : EP (lim_DCPO Dn pn) E,
  (forall n, ep_comp (Dn n) (lim_DCPO Dn pn) E (ep_lim Dn pn n) m = r n) /\
  forall m' : EP (lim_DCPO Dn pn) E,
    (forall n, ep_comp (Dn n) (lim_DCPO Dn pn) E (ep_lim Dn pn n) m' = r n) ->
    m' = m.
Proof.
intro Hr. exists (med Dn pn E r Hr). split.
- exact (med_comp Dn pn E r Hr).
- exact (med_unique Dn pn E r Hr).
Qed.
