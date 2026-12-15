From Stdlib Require Import FunctionalExtensionality.
From HO Require Export Compat.

Set Implicit Arguments.

(* programs returning elements of sets *)
Section Sets.

Variable F : SIG.

Definition sret (X : Type) (x : X) : itree F (discrete_DCPO X) :=
pure F (discrete_DCPO X) x.

(* bind with a continuation defined on a set *)
Definition sbind (Y : Type) (D : DCPO)
(m : itree F (discrete_DCPO Y)) (k : Y -> itree F D) : itree F D :=
fbind m (of_set (itree F D) k).

Lemma sbind_sret_left (Y : Type) (D : DCPO) (a : Y)
(k : Y -> itree F D) :
sbind (sret a) k = k a.
Proof.
apply fbind_pure.
Qed.

Lemma sbind_sret_right (Y : Type) (m : itree F (discrete_DCPO Y)) :
sbind m (@sret Y) = m.
Proof.
unfold sbind.
etransitivity; [ | apply fbind_fret_right].
f_equal.
now apply CONT_equal.
Qed.

Lemma sbind_assoc (X Y : Type) (D : DCPO)
(m : itree F (discrete_DCPO X))
(f : X -> itree F (discrete_DCPO Y)) (g : Y -> itree F D) :
sbind (sbind m f) g = sbind m (fun x => sbind (f x) g).
Proof.
unfold sbind.
rewrite fbind_assoc.
f_equal.
now apply CONT_equal.
Qed.

Lemma sbind_fbot (Y : Type) (D : DCPO) (k : Y -> itree F D) :
sbind (fbot F (discrete_DCPO Y)) k = fbot F D.
Proof.
apply fbind_fbot.
Qed.

(* continuity in a continuation that ignores its argument *)
Lemma sbind_const_continuous (Y : Type) (D : DCPO)
(m : itree F (discrete_DCPO Y)) :
is_continuous (P1 := itree F D) (P2 := itree F D)
 (fun w => sbind m (fun _ : Y => w)).
Proof.
apply (@comp_is_continuous (itree F D)
 (CONT_DCPO (discrete_DCPO Y) (itree F D)) (itree F D)
 (fun K => fbind m K) (fun w => of_set (itree F D) (fun _ : Y => w))).
- exact (@fbind_is_continuous_snd F (discrete_DCPO Y) D m).
- apply (@comp_is_continuous (itree F D)
   (EXP_DCPO Y (itree F D))
   (CONT_DCPO (discrete_DCPO Y) (itree F D))
   (@of_set Y (itree F D)) (fun w (_ : Y) => w)).
  + apply of_set_continuous.
  + apply (@exp_is_continuous (itree F D) Y (itree F D)).
    intro y.
    exact (@id_is_continuous (itree F D)).
Qed.

(* the congruence and the operations *)
Unset Implicit Arguments.
Variable R : forall D : DCPO, itree F D -> itree F D -> Prop.
Set Implicit Arguments.

Lemma cong_sbind (Y : Type) (D : DCPO)
(m1 m2 : itree F (discrete_DCPO Y)) (k1 k2 : Y -> itree F D) :
@mcong (itree_monad F) R (discrete_DCPO Y) m1 m2 ->
(forall y, @mcong (itree_monad F) R D (k1 y) (k2 y)) ->
@mcong (itree_monad F) R D (sbind m1 k1) (sbind m2 k2).
Proof.
intros Hm Hk.
now apply cong_bind.
Qed.

(* the monad laws, as congruences *)
Lemma cong_sret_left (X : Type) (D : DCPO) (a : X)
(f : X -> itree F D) :
@mcong (itree_monad F) R D (sbind (sret a) f) (f a).
Proof.
rewrite sbind_sret_left.
apply cong_refl.
Qed.

Lemma cong_sret_right (X : Type) (m : itree F (discrete_DCPO X)) :
@mcong (itree_monad F) R (discrete_DCPO X) (sbind m (fun x => sret x)) m.
Proof.
change (fun x : X => sret x) with (@sret X).
rewrite sbind_sret_right.
apply cong_refl.
Qed.

End Sets.

Global Instance Proper_sbind (F : SIG)
(R : forall D : DCPO, itree F D -> itree F D -> Prop)
(Y : Type) (D : DCPO) :
Proper (@mcong (itree_monad F) R (discrete_DCPO Y) ==>
 pointwise_relation Y (@mcong (itree_monad F) R D) ==> @mcong (itree_monad F) R D)
 (@sbind F Y D).
Proof.
intros m1 m2 Hm k1 k2 Hk.
now apply cong_sbind.
Qed.

Declare Scope cset_scope.
Delimit Scope cset_scope with cset.

Notation "'do' x <- m1 ; m2" := (sbind m1 (fun x => m2))
 (at level 60, x name, m1 at level 50, m2 at level 60) : cset_scope.
Notation "m1 ;; m2" := (sbind m1 (fun _ => m2))
 (at level 60, m2 at level 60) : cset_scope.
