From Stdlib Require Import FunctionalExtensionality ProofIrrelevance.
From HO Require Export DomainFunctor.

Unset Implicit Arguments.

(* a monotone bijection with a monotone inverse is continuous *)
Lemma order_iso_continuous (P Q : DCPO) (f : P -> Q) (g : Q -> P) :
(forall x, g (f x) = x) -> (forall y, f (g y) = y) ->
is_monotonic (P1 := P) (P2 := Q) f -> is_monotonic (P1 := Q) (P2 := P) g ->
is_continuous (P1 := P) (P2 := Q) f.
Proof.
intros Hgf Hfg Hf Hg S Hd.
exists (monotonic_directed S f Hf Hd).
apply is_lub_lub_eq1. split.
- intros y (x & Hx & Hy). subst y. apply Hf. now apply lub_is_upper.
- intros z Hz. rewrite <- (Hfg z). apply Hf. apply lub_is_minimal.
  intros x Hx. rewrite <- (Hgf x). apply Hg. apply Hz.
  now apply member_fmap.
Qed.

(* the disjoint sum is the sum of a family indexed by two elements *)
Section SumFamily.

Variables D E : DCPO.

Definition two (b : bool) : DCPO := if b then D else E.

Local Abbreviation SF := (SG_DCPO bool two).
Local Abbreviation SU := (SUM_DCPO D E).

Definition to_fam (z : SU) : SF :=
match z with
| inl x => sg bool two true x
| inr y => sg bool two false y
end.

Definition of_fam (w : SF) : SU :=
match w with
| existT _ true x => inl x
| existT _ false y => inr y
end.

Lemma of_to_fam (z : SU) : of_fam (to_fam z) = z.
Proof.
now destruct z.
Qed.

Lemma to_of_fam (w : SF) : to_fam (of_fam w) = w.
Proof.
now destruct w as ([ | ] & x).
Qed.

Lemma to_fam_monotonic : is_monotonic (P1 := SU) (P2 := SF) to_fam.
Proof.
intros [x | y] [x' | y'] H; cbn in H; try contradiction.
- now apply (sg_le_same bool two true).
- now apply (sg_le_same bool two false).
Qed.

Lemma of_fam_monotonic : is_monotonic (P1 := SF) (P2 := SU) of_fam.
Proof.
intros ([ | ] & x) w H.
- destruct (sg_le_inv_l bool two true x w H) as (x' & Hw & Hx). subst w.
  exact Hx.
- destruct (sg_le_inv_l bool two false x w H) as (x' & Hw & Hx). subst w.
  exact Hx.
Qed.

Lemma to_fam_continuous : is_continuous (P1 := SU) (P2 := SF) to_fam.
Proof.
exact (order_iso_continuous SU SF to_fam of_fam of_to_fam to_of_fam
  to_fam_monotonic of_fam_monotonic).
Qed.

Lemma of_fam_continuous : is_continuous (P1 := SF) (P2 := SU) of_fam.
Proof.
exact (order_iso_continuous SF SU of_fam to_fam to_of_fam of_to_fam
  of_fam_monotonic to_fam_monotonic).
Qed.

(* the two sums are related by continuous inverse bijections *)
Theorem sum_is_family :
exists (f : CONT SU SF) (g : CONT SF SU),
  (forall z, fonc g (fonc f z) = z) /\ (forall w, fonc f (fonc g w) = w) /\
  (forall x : D, fonc f (inl x) = sg bool two true x) /\
  (forall y : E, fonc f (inr y) = sg bool two false y).
Proof.
exists (@Build_CONT SU SF to_fam to_fam_continuous),
  (@Build_CONT SF SU of_fam of_fam_continuous).
repeat split.
- exact of_to_fam.
- exact to_of_fam.
Qed.

End SumFamily.
