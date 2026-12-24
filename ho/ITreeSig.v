(* The labels and the responses of a signature. *)
From Stdlib Require Import Classical FunctionalExtensionality
 ProofIrrelevance Eqdep.
From HO Require Export NTreeIface SumCont.

(* extension by the least element of a function on one summand *)
Section SgExt.

Variable A : Type.
Variable B : A -> DCPO.
Variable Y : CPO.

Definition sgext (a : A) (k : B a -> Y) (x : SG A B) : Y :=
match oracle (a = projT1 x) with
| left e => k (eq_rect_r (fun a => B a) (projT2 x) e)
| right _ => bot
end.

Lemma sgext_at (a : A) (k : B a -> Y) (b : B a) :
sgext a k (sg A B a b) = k b.
Proof.
unfold sgext, sg. cbn [projT1 projT2].
destruct (oracle (a = a)) as [e | ne]; [|now elim ne].
now rewrite (proof_irrelevance _ e eq_refl).
Qed.

Lemma sgext_continuous (a : A) (k : B a -> Y) :
is_continuous (P1 := B a) (P2 := Y) k ->
is_continuous (P1 := SG_DCPO A B) (P2 := Y) (sgext a k).
Proof.
intro Hk. apply sg_case_continuous. intro a'.
unfold sgext, sg. cbn [projT1 projT2].
destruct (oracle (a = a')) as [e | ne].
- destruct e. exact Hk.
- apply (cst_is_continuous (P1 := B a') (P2 := Y)).
Qed.

End SgExt.

(* the labels and the responses, for fixed arguments and responses *)
Section Sig.

Variable A : Type.
Variable L : A -> DCPO.
Variable B : A -> DCPO.

Definition LabF (D : DCPO) (o : option A) : DCPO :=
match o with None => D | Some a => (L a) end.

Definition Lab (D : DCPO) : DCPO := SG_DCPO (option A) (LabF D).
Definition Pos : DCPO := SG_DCPO A (fun a => B a).

(* the embedding of the responses of a in all responses *)
Definition sgC (a : A) : CONT (B a) Pos :=
@Build_CONT (B a) Pos (sg A (fun a => B a) a)
  (sg_continuous A (fun a => B a) a).

(* a function on the responses of a, as a function on all responses *)
Definition sgextC (Y : CPO) (a : A) (k : CONT (B a) Y) : CONT Pos Y :=
@Build_CONT Pos Y (sgext A (fun a => B a) Y a (fonc k))
  (sgext_continuous A (fun a => B a) Y a (fonc k) (cont k)).

Lemma lift_lab_inj (D : DCPO) (l l' : Lab D) : lift l = lift l' -> l = l'.
Proof.
intro H.
exact (f_equal (fun o => match o with lift m => m | lbot => l end) H).
Qed.

Definition lret (D : DCPO) (d : D) : Lab D := sg (option A) (LabF D) None d.
Definition lop (D : DCPO) (a : A) (u : L a) : Lab D :=
sg (option A) (LabF D) (Some a) u.

End Sig.
