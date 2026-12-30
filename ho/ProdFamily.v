From Stdlib Require Import FunctionalExtensionality ProofIrrelevance.
From HO Require Export SumFamily.

Unset Implicit Arguments.

(* the product of a family of DCPOs, ordered component by component *)
Section FamProduct.

Variable A : Type.
Variable D : A -> DCPO.

Definition FP_Poset : Poset :=
{| carrier := forall a, D a;
   ord := fun f g => forall a, f a <= g a;
   refl := ltac:(cbn; intros; apply refl);
   trans := ltac:(cbn; intros; eapply trans; eauto);
   antisym := ltac:(cbn; intros; extensionality w; apply antisym; auto) |}.

(* the components of the members of a set *)
Definition fpr (S : Setof FP_Poset) (a : A) : Setof (D a) :=
fmap S (fun f => f a).

Lemma fpr_directed (S : Setof FP_Poset) (a : A) :
is_directed S -> is_directed (fpr S a).
Proof.
intros (Hne & Hd). split.
- apply not_empty_member. apply not_empty_member in Hne.
  destruct Hne as (f & Hm). exists (f a). now exists f.
- intros x y (f1 & Hm1 & ->) (f2 & Hm2 & ->).
  destruct (Hd _ _ Hm1 Hm2) as (f & Hm & H1 & H2).
  exists (f a). split; [now exists f | split; [apply H1 | apply H2]].
Qed.

Lemma fpr_lub (S : Setof FP_Poset) (Hd : is_directed S) :
is_lub S (fun a => lub (fpr S a) (fpr_directed S a Hd)).
Proof.
split.
- intros f Hf a.
  apply (proj1 (lub_is_lub (fpr S a) (fpr_directed S a Hd))). now exists f.
- intros g Hg a.
  apply (proj2 (lub_is_lub (fpr S a) (fpr_directed S a Hd))).
  intros y (f & Hf & ->). exact (Hg f Hf a).
Qed.

(* the product is a DCPO, with lubs in every component *)
Definition FP_DCPO : DCPO :=
{| dcpo_poset := FP_Poset;
   lub := fun S Hd => fun a => lub (fpr S a) (fpr_directed S a Hd);
   lub_is_lub := fpr_lub |}.

End FamProduct.

(* the product of a family of CPOs is a CPO *)
Definition FP_CPO (A : Type) (X : A -> CPO) : CPO :=
{| dcpo_cpo := FP_DCPO A (fun a => X a); bot := fun a => @bot (X a);
   bot_least := fun x a => @bot_least (X a) (x a) |}.

(* the binary product is the product of a family indexed by two elements *)
Section ProdFamily.

Variables D E : DCPO.

Local Abbreviation PF := (FP_DCPO bool (two D E)).
Local Abbreviation PR := (PROD_DCPO D E).

Definition to_pfam (z : PR) : PF :=
fun b => match b return two D E b with true => fst z | false => snd z end.

Definition of_pfam (w : PF) : PR := (w true, w false).

Lemma of_to_pfam (z : PR) : of_pfam (to_pfam z) = z.
Proof.
now destruct z.
Qed.

Lemma to_of_pfam (w : PF) : to_pfam (of_pfam w) = w.
Proof.
extensionality b. now destruct b.
Qed.

Lemma to_pfam_monotonic : is_monotonic (P1 := PR) (P2 := PF) to_pfam.
Proof.
intros z z' (H1 & H2) b. now destruct b.
Qed.

Lemma of_pfam_monotonic : is_monotonic (P1 := PF) (P2 := PR) of_pfam.
Proof.
intros w w' H. split; [exact (H true) | exact (H false)].
Qed.

Lemma to_pfam_continuous : is_continuous (P1 := PR) (P2 := PF) to_pfam.
Proof.
exact (order_iso_continuous PR PF to_pfam of_pfam of_to_pfam to_of_pfam
  to_pfam_monotonic of_pfam_monotonic).
Qed.

Lemma of_pfam_continuous : is_continuous (P1 := PF) (P2 := PR) of_pfam.
Proof.
exact (order_iso_continuous PF PR of_pfam to_pfam to_of_pfam of_to_pfam
  of_pfam_monotonic to_pfam_monotonic).
Qed.

(* the two products are related by continuous inverse bijections *)
Theorem prod_is_family :
exists (f : CONT PR PF) (g : CONT PF PR),
  (forall z, fonc g (fonc f z) = z) /\ (forall w, fonc f (fonc g w) = w) /\
  (forall (x : D) (y : E), fonc f (x, y) true = x) /\
  (forall (x : D) (y : E), fonc f (x, y) false = y).
Proof.
exists (@Build_CONT PR PF to_pfam to_pfam_continuous),
  (@Build_CONT PF PR of_pfam of_pfam_continuous).
repeat split.
- exact of_to_pfam.
- exact to_of_pfam.
Qed.

End ProdFamily.
