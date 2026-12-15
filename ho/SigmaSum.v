From Stdlib Require Import Classical ProofIrrelevance IndefiniteDescription.
From Domain Require Export FunSpace.

(* sum of a family of DCPOs *)
Section SigmaSum.

Variable A : Type.
Variable L : A -> DCPO.

Definition SG : Type := {a : A & L a}.

Definition sg (a : A) (x : L a) : SG := existT _ a x.

(* same index, and components in order *)
Definition sg_le (p q : SG) : Prop :=
exists e : projT1 p = projT1 q,
  ord (eq_rect _ (fun a => L a) (projT2 p) _ e) (projT2 q).

Lemma sg_le_same (a : A) (x y : L a) : sg_le (sg a x) (sg a y) <-> x <= y.
Proof.
split.
- intros (e & H). cbn in e, H.
  now rewrite (proof_irrelevance _ e eq_refl) in H.
- intro H. now exists eq_refl.
Qed.

Lemma sg_le_inv_l (a : A) (x : L a) (q : SG) :
sg_le (sg a x) q -> exists y, q = sg a y /\ x <= y.
Proof.
destruct q as (b & y). intros (e & H). cbn in e. subst b.
cbn in H. now exists y.
Qed.

Lemma sg_le_inv_r (p : SG) (a : A) (y : L a) :
sg_le p (sg a y) -> exists x, p = sg a x /\ x <= y.
Proof.
destruct p as (b & x). intros (e & H). cbn in e. subst b.
cbn in H. now exists x.
Qed.

Lemma sg_le_refl (p : SG) : sg_le p p.
Proof.
destruct p as (a & x). apply sg_le_same, refl.
Qed.

Lemma sg_le_trans (p q r : SG) : sg_le p q -> sg_le q r -> sg_le p r.
Proof.
destruct p as (a & x). intros H1 H2.
destruct (sg_le_inv_l a x q H1) as (y & Hq & Hxy). subst q.
destruct (sg_le_inv_l a y r H2) as (z & Hr & Hyz). subst r.
apply sg_le_same. now apply (trans x y z).
Qed.

Lemma sg_le_antisym (p q : SG) : sg_le p q -> sg_le q p -> p = q.
Proof.
destruct p as (a & x). intros H1 H2.
destruct (sg_le_inv_l a x q H1) as (y & Hq & Hxy). subst q.
apply sg_le_same in H2.
unfold sg. f_equal. now apply antisym.
Qed.

Definition SG_Poset : Poset :=
{|
  carrier := SG;
  ord := sg_le;
  refl := sg_le_refl;
  trans := sg_le_trans;
  antisym := sg_le_antisym
|}.

(* the elements of a set that have index a *)
Definition slice (S : Setof SG) (a : A) : Setof (L a) :=
fun x => S (sg a x).

Lemma sg_mono (a : A) : is_monotonic (P1 := L a) (P2 := SG_Poset) (sg a).
Proof.
intros x y H. now apply sg_le_same.
Qed.

Lemma slice_directed (S : Setof SG_Poset) (a : A) (x : L a) :
is_directed S -> member S (sg a x) -> is_directed (slice S a).
Proof.
intros (_ & Hd) Hx. split.
- apply not_empty_member. now exists x.
- intros y z Hy Hz.
  destruct (Hd _ _ Hy Hz) as (w & Hw & H1 & H2).
  destruct (sg_le_inv_l a y w H1) as (u & Hu & Hyu). subst w.
  exists u. repeat split; auto.
  now apply sg_le_same in H2.
Qed.

(* a lub with index a is the lub of the slice at a *)
Lemma slice_is_lub (S : Setof SG_Poset) (a : A) (z : L a) :
is_lub S (sg a z) -> is_lub (slice S a) z.
Proof.
intros (Hu & Hm). split.
- intros x Hx. apply (sg_le_same a). now apply Hu.
- intros w Hw. apply (sg_le_same a). apply Hm.
  intros q Hq.
  destruct (sg_le_inv_r q a z (Hu q Hq)) as (x & Heq & _). subst q.
  apply sg_le_same. now apply Hw.
Qed.

Lemma slice_lub_is_lub (S : Setof SG_Poset) (a : A) (x z : L a) :
is_directed S -> member S (sg a x) -> is_lub (slice S a) z ->
is_lub S (sg a z).
Proof.
intros (_ & Hd) Hx (Hu & Hm). split.
- intros q Hq.
  destruct (Hd _ _ Hx Hq) as (w & Hw & H1 & H2).
  destruct (sg_le_inv_l a x w H1) as (u & Heq & _). subst w.
  destruct (sg_le_inv_r q a u H2) as (y & Heq & _). subst q.
  apply sg_le_same. now apply Hu.
- intros w Hw.
  destruct (sg_le_inv_l a x w (Hw _ Hx)) as (u & Heq & _). subst w.
  apply sg_le_same. apply Hm.
  intros y Hy. apply (sg_le_same a). now apply Hw.
Qed.

Lemma directed_member (S : Setof SG_Poset) :
is_directed S -> {p : SG | member S p}.
Proof.
intros (Hne & _).
apply constructive_indefinite_description.
now apply not_empty_member.
Qed.

Definition sg_lub (S : Setof SG_Poset) (Hd : is_directed S) : SG_Poset :=
match directed_member S Hd with
| exist _ (existT _ a x) Hx =>
    sg a (lub (slice S a) (slice_directed S a x Hd Hx))
end.

Lemma sg_lub_is_lub (S : Setof SG_Poset) (Hd : is_directed S) :
is_lub S (sg_lub S Hd).
Proof.
unfold sg_lub.
destruct (directed_member S Hd) as ((a & x) & Hx).
apply (slice_lub_is_lub S a x); auto.
apply lub_is_lub.
Qed.

Definition SG_DCPO : DCPO :=
{|
  dcpo_poset := SG_Poset;
  lub := sg_lub;
  lub_is_lub := sg_lub_is_lub
|}.

End SigmaSum.
