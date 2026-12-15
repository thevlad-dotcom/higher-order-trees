From Stdlib Require Import FunctionalExtensionality ProofIrrelevance.
From Domain Require Export Cont.
From HO Require Export TreeLib.

Unset Implicit Arguments.

(* embedding-projection pairs between DCPOs *)
Record EP (D E : DCPO) : Type := {
  emb : CONT D E;
  prj : CONT E D;
  prj_emb : forall x : D, fonc prj (fonc emb x) = x;
  emb_prj : forall y : E, fonc emb (fonc prj y) <= y
}.

Arguments emb {D E} _.
Arguments prj {D E} _.
Arguments prj_emb {D E} _ _.
Arguments emb_prj {D E} _ _.

Section Facts.

Variables D E : DCPO.
Variable p : EP D E.

Local Abbreviation e := (fonc (emb p)).
Local Abbreviation r := (fonc (prj p)).

Lemma emb_mono (x x' : D) : x <= x' -> e x <= e x'.
Proof.
exact (continuous_implies_monotonic e (cont (emb p)) x x').
Qed.

Lemma prj_mono (y y' : E) : y <= y' -> r y <= r y'.
Proof.
exact (continuous_implies_monotonic r (cont (prj p)) y y').
Qed.

(* the embedding is the lower adjoint of the projection *)
Lemma ep_adjoint (x : D) (y : E) : e x <= y <-> x <= r y.
Proof.
split; intro H.
- rewrite <- (prj_emb p x). now apply prj_mono.
- apply (trans _ (e (r y))); [now apply emb_mono | apply emb_prj].
Qed.

(* the embedding reflects the order *)
Lemma emb_le (x x' : D) : e x <= e x' <-> x <= x'.
Proof.
split; [ | apply emb_mono].
intro H. apply ep_adjoint in H. now rewrite prj_emb in H.
Qed.

Lemma emb_injective (x x' : D) : e x = e x' -> x = x'.
Proof.
intro H. apply antisym; apply emb_le; rewrite H; apply refl.
Qed.

(* the embedding preserves all existing lubs *)
Lemma emb_lub (S : Setof D) (l : D) :
is_lub S l -> is_lub (fmap S e) (e l).
Proof.
intros (Hu & Hl). split.
- intros y (x & Hx & Hy). subst. apply emb_mono. now apply Hu.
- intros y Hy. apply ep_adjoint. apply Hl.
  intros x Hx. apply ep_adjoint. apply Hy. now exists x.
Qed.

(* the embedding preserves least elements *)
Lemma emb_least (b : D) :
(forall x : D, b <= x) -> forall y : E, e b <= y.
Proof.
intros Hb y. apply ep_adjoint. apply Hb.
Qed.

End Facts.

Section Unique.

Variables D E : DCPO.
Variables p q : EP D E.

(* each component of a pair determines the other *)
Lemma prj_unique : emb p = emb q -> prj p = prj q.
Proof.
intro H. apply CONT_equal. extensionality y.
apply antisym.
- apply (ep_adjoint D E q). rewrite <- H. apply emb_prj.
- apply (ep_adjoint D E p). rewrite H. apply emb_prj.
Qed.

Lemma emb_unique : prj p = prj q -> emb p = emb q.
Proof.
intro H. apply CONT_equal. extensionality x.
apply antisym.
- apply (ep_adjoint D E p). rewrite H. rewrite prj_emb. apply refl.
- apply (ep_adjoint D E q). rewrite <- H. rewrite prj_emb. apply refl.
Qed.

Lemma EP_equal : emb p = emb q -> p = q.
Proof.
intro H. assert (H' := prj_unique H).
destruct p as [e1 r1 a1 b1], q as [e2 r2 a2 b2]. cbn in H, H'.
subst e2 r2. f_equal; apply proof_irrelevance.
Qed.

End Unique.

(* the identity pair *)
Definition idC (D : DCPO) : CONT D D :=
@Build_CONT D D id (id_is_continuous (P := D)).

Definition ep_id (D : DCPO) : EP D D :=
{| emb := idC D; prj := idC D;
   prj_emb := fun x => eq_refl;
   emb_prj := fun y => refl y |}.

(* composition of pairs *)
Section Comp.

Variables D E G : DCPO.
Variable p : EP D E.
Variable q : EP E G.

Lemma comp_prj_emb (x : D) :
fonc (ccomp (prj p) (prj q)) (fonc (ccomp (emb q) (emb p)) x) = x.
Proof.
cbn. now rewrite !prj_emb.
Qed.

Lemma comp_emb_prj (z : G) :
fonc (ccomp (emb q) (emb p)) (fonc (ccomp (prj p) (prj q)) z) <= z.
Proof.
cbn.
apply (trans _ (fonc (emb q) (fonc (prj q) z))); [ | apply emb_prj].
apply (emb_mono E G q). apply emb_prj.
Qed.

Definition ep_comp : EP D G :=
{| emb := ccomp (emb q) (emb p); prj := ccomp (prj p) (prj q);
   prj_emb := comp_prj_emb; emb_prj := comp_emb_prj |}.

End Comp.

Lemma ep_comp_id_l (D E : DCPO) (p : EP D E) :
ep_comp D D E (ep_id D) p = p.
Proof.
apply EP_equal. now apply CONT_equal.
Qed.

Lemma ep_comp_id_r (D E : DCPO) (p : EP D E) :
ep_comp D E E p (ep_id E) = p.
Proof.
apply EP_equal. now apply CONT_equal.
Qed.

Lemma ep_comp_assoc (D E G H : DCPO) (p : EP D E) (q : EP E G)
(s : EP G H) :
ep_comp D G H (ep_comp D E G p q) s =
ep_comp D E H p (ep_comp E G H q s).
Proof.
apply EP_equal. now apply CONT_equal.
Qed.
