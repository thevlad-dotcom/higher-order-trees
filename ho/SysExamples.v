(* An example of a system: trees with a forest of subtrees. *)
From Stdlib Require Import FunctionalExtensionality.
From HO Require Export SysFunctor.

Unset Implicit Arguments.

Section TreesForests.

(* the labels of the nodes *)
Variable D : DCPO.

(* two unknowns: true for trees, false for forests *)
Local Abbreviation I := bool.

(* a tree is undefined, or a label with a forest *)
Definition TreeG : PSADM I :=
slift_p I (sprod I (sconst I D) (sproj I false)).

(* a forest is undefined, empty, or a tree with a forest *)
Definition ForestG : PSADM I :=
slift_p I (ssum I (sconst I U) (sprod I (sproj I true) (sproj I false))).

Definition TF (i : I) : PSADM I := if i then TreeG else ForestG.

(* the solution *)
Definition Tree : CPO := ST I TF true.
Definition Forest : CPO := ST I TF false.

(* the two equations, on the solution *)
Lemma tree_eq :
(SF I TF (ST I TF) true : DCPO) = LIFT_DCPO (PROD_DCPO D Forest).
Proof. reflexivity. Qed.

Lemma forest_eq :
(SF I TF (ST I TF) false : DCPO) =
LIFT_DCPO (SG_DCPO bool (fun b : bool =>
  if b then U else PROD_DCPO Tree Forest)).
Proof.
change (LIFT_DCPO (SG_DCPO bool (fun b : bool =>
  sob I (sraw I (if b then sconst I U
    else sprod I (sproj I true) (sproj I false))) (ST I TF))) =
  LIFT_DCPO (SG_DCPO bool (fun b : bool =>
    if b then U else PROD_DCPO Tree Forest))).
f_equal. f_equal. extensionality b. now destruct b.
Qed.

(* the constructors *)
Definition tnode (d : D) (f : Forest) : Tree :=
fonc (Sfold I TF true) (lift (d, f)).

Lemma tnode_unfold (d : D) (f : Forest) :
fonc (Sunfold I TF true) (tnode d f) = lift (d, f).
Proof. exact (sys_unfold_fold I TF true (lift (d, f))). Qed.

(* every tree is undefined or a node *)
Lemma tree_cases (t : Tree) :
t = fonc (Sfold I TF true) lbot \/ exists d f, t = tnode d f.
Proof.
rewrite <- (sys_fold_unfold I TF true t).
destruct (fonc (Sunfold I TF true) t) as [(d & f) | ].
- right. now exists d, f.
- now left.
Qed.

(* delta on a node: the label is kept, the forest goes through h false *)
Lemma delta_tnode (h : FEND I (ST I TF)) (d : D) (f : Forest) :
fonc (Sdelta I TF h true) (tnode d f) = tnode d (fonc (h false) f).
Proof.
change (fonc (Sfold I TF true) (fonc (sact I (TF true) (ST I TF) h)
  (fonc (Sunfold I TF true) (tnode d f))) = tnode d (fonc (h false) f)).
rewrite tnode_unfold. reflexivity.
Qed.

(* canonicity for trees and forests *)
Theorem tf_canonical (h : FEND I (ST I TF)) :
(forall i x, fonc (Sdelta I TF h i) x <= fonc (h i) x) ->
forall i x, x <= fonc (h i) x.
Proof. exact (sys_delta_least I TF h). Qed.

End TreesForests.
