From Stdlib Require Import FunctionalExtensionality.
From HO Require Export ITMonad.

Set Implicit Arguments.

Section Triggers.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).

Lemma trigger_continuous (a : A) :
is_continuous (P1 := L a) (P2 := IT A SL SB (B a)) (trigger A SL SB a).
Proof.
exact (comp_is_continuous (P1 := L a) (P2 := Lab A L (B a))
  (P3 := IT A SL SB (B a))
  (fun l => NodeC A SL SB (B a) l
     (sgextC A B (IT A SL SB (B a)) a (retC A SL SB (B a))))
  (sg (option A) (LabF A L (B a)) (Some a))
  (NodeC_cont_l A SL SB (B a)
     (sgextC A B (IT A SL SB (B a)) a (retC A SL SB (B a))))
  (sg_continuous (option A) (LabF A L (B a)) (Some a))).
Qed.

Variable M : MONAD.

(* a morphism from the trees, restricted to the triggers *)
Definition on_triggers (theta : MONAD_MORPHISM (ITM A SL SB) M) (a : A) :
CONT (L a) (M (B a)) :=
mkC (fun u => theta (B a) (trigger A SL SB a u))
  (comp_is_continuous (P1 := L a) (P2 := IT A SL SB (B a)) (P3 := M (B a))
     (theta (B a)) (trigger A SL SB a)
     (@mmor_continuous _ _ theta (B a)) (@trigger_continuous a)).

(* morphisms that agree on the triggers are equal *)
Theorem mmor_eq_on_triggers (theta theta' : MONAD_MORPHISM (ITM A SL SB) M) :
(forall a u, theta (B a) (trigger A SL SB a u) =
             theta' (B a) (trigger A SL SB a u)) ->
forall D t, theta D t = theta' D t.
Proof.
intros H D t.
etransitivity.
- exact (@ITM_free A SL SB M (on_triggers theta') theta H D t).
- symmetry.
  exact (@ITM_free A SL SB M (on_triggers theta') theta'
    (fun a u => eq_refl) D t).
Qed.

End Triggers.

(* the sum of two families of fixed arguments or responses *)
Section Sum12.

Variable A1 A2 : Type.
Variable L1 B1 : A1 -> DCPO.
Variable L2 B2 : A2 -> DCPO.

Definition L12 (x : A1 + A2) : DCPO :=
match x with inl a => L1 a | inr a => L2 a end.
Definition B12 (x : A1 + A2) : DCPO :=
match x with inl a => B1 a | inr a => B2 a end.

End Sum12.

Unset Implicit Arguments.

(* the trees over a signature whose operations are a sum *)
Section Coprod.

Variable A1 A2 : Type.
Variables SL SB : A1 + A2 -> SADM DCPO.

Local Abbreviation A12 := (A1 + A2)%type.

(* the arguments and responses of each part, at the trees over the sum *)
Definition PL1 (a : A1) : DCPO := NL A12 SL SB (inl a).
Definition PB1 (a : A1) : DCPO := NB A12 SL SB (inl a).
Definition PL2 (a : A2) : DCPO := NL A12 SL SB (inr a).
Definition PB2 (a : A2) : DCPO := NB A12 SL SB (inr a).

(* the trees over each part, with these arguments and responses fixed *)
Local Abbreviation T1 := (ITM A1 (cst A1 PL1) (cst A1 PB1)).
Local Abbreviation T2 := (ITM A2 (cst A2 PL2) (cst A2 PB2)).
Local Abbreviation T12 := (ITM A12 SL SB).

Definition in_left_hd (a : A1) : CONT (PL1 a) (T12 (PB1 a)) :=
mkC (trigger A12 SL SB (inl a)) (@trigger_continuous A12 SL SB (inl a)).

Definition in_right_hd (a : A2) : CONT (PL2 a) (T12 (PB2 a)) :=
mkC (trigger A12 SL SB (inr a)) (@trigger_continuous A12 SL SB (inr a)).

Definition free_in_left : MONAD_MORPHISM T1 T12 :=
interp_mor A1 (cst A1 PL1) (cst A1 PB1) T12 in_left_hd.

Definition free_in_right : MONAD_MORPHISM T2 T12 :=
interp_mor A2 (cst A2 PL2) (cst A2 PB2) T12 in_right_hd.

Definition copair_hd (M : MONAD) (f : MONAD_MORPHISM T1 M)
(g : MONAD_MORPHISM T2 M) (x : A12) :
CONT (NL A12 SL SB x) (M (NB A12 SL SB x)) :=
match x as x' return CONT (NL A12 SL SB x') (M (NB A12 SL SB x')) with
| inl a => @on_triggers A1 (cst A1 PL1) (cst A1 PB1) M f a
| inr a => @on_triggers A2 (cst A2 PL2) (cst A2 PB2) M g a
end.

Definition free_from_coproduct (M : MONAD)
(f : MONAD_MORPHISM T1 M) (g : MONAD_MORPHISM T2 M) : MONAD_MORPHISM T12 M :=
interp_mor A12 SL SB M (copair_hd M f g).

Lemma free_in_left_law (M : MONAD)
(f : MONAD_MORPHISM T1 M) (g : MONAD_MORPHISM T2 M) (D : DCPO) (m1 : T1 D) :
free_from_coproduct M f g D (free_in_left D m1) = f D m1.
Proof.
apply (@mmor_eq_on_triggers A1 (cst A1 PL1) (cst A1 PB1) M
  (mmor_comp (free_from_coproduct M f g) free_in_left) f).
intros a u.
change (free_from_coproduct M f g (PB1 a)
  (free_in_left (PB1 a) (trigger A1 (cst A1 PL1) (cst A1 PB1) a u)) =
  f (PB1 a) (trigger A1 (cst A1 PL1) (cst A1 PB1) a u)).
unfold free_in_left. rewrite interp_mor_trigger.
exact (interp_mor_trigger A12 SL SB M (copair_hd M f g) (inl a) u).
Qed.

Lemma free_in_right_law (M : MONAD)
(f : MONAD_MORPHISM T1 M) (g : MONAD_MORPHISM T2 M) (D : DCPO) (m2 : T2 D) :
free_from_coproduct M f g D (free_in_right D m2) = g D m2.
Proof.
apply (@mmor_eq_on_triggers A2 (cst A2 PL2) (cst A2 PB2) M
  (mmor_comp (free_from_coproduct M f g) free_in_right) g).
intros a u.
change (free_from_coproduct M f g (PB2 a)
  (free_in_right (PB2 a) (trigger A2 (cst A2 PL2) (cst A2 PB2) a u)) =
  g (PB2 a) (trigger A2 (cst A2 PL2) (cst A2 PB2) a u)).
unfold free_in_right. rewrite interp_mor_trigger.
exact (interp_mor_trigger A12 SL SB M (copair_hd M f g) (inr a) u).
Qed.

Lemma free_from_coproduct_unique (M : MONAD)
(f : MONAD_MORPHISM T1 M) (g : MONAD_MORPHISM T2 M) (h : MONAD_MORPHISM T12 M) :
(forall D m1, h D (free_in_left D m1) = f D m1) ->
(forall D m2, h D (free_in_right D m2) = g D m2) ->
forall D m, free_from_coproduct M f g D m = h D m.
Proof.
intros Hf Hg D m. symmetry.
apply (ITM_free A12 SL SB M (copair_hd M f g) h).
intros [a|a] u; cbn [copair_hd].
- change (h (PB1 a) (trigger A12 SL SB (inl a) u) =
    f (PB1 a) (trigger A1 (cst A1 PL1) (cst A1 PB1) a u)).
  rewrite <- Hf. f_equal. symmetry.
  exact (interp_mor_trigger A1 (cst A1 PL1) (cst A1 PB1) T12 in_left_hd a u).
- change (h (PB2 a) (trigger A12 SL SB (inr a) u) =
    g (PB2 a) (trigger A2 (cst A2 PL2) (cst A2 PB2) a u)).
  rewrite <- Hg. f_equal. symmetry.
  exact (interp_mor_trigger A2 (cst A2 PL2) (cst A2 PB2) T12 in_right_hd a u).
Qed.

(* the trees over the sum are the coproduct of the trees over the parts *)
Definition it_coproduct : COPRODUCT T1 T2 :=
{|
  coproduct := T12;
  in_left := free_in_left;
  in_right := free_in_right;
  from_coproduct := free_from_coproduct;
  in_left_law := free_in_left_law;
  in_right_law := free_in_right_law;
  from_coproduct_unique := free_from_coproduct_unique
|}.

End Coprod.

(* for two effect signatures: the coproduct of their trees *)
Definition eff_coproduct (A1 A2 : Type) (L1 B1 : A1 -> DCPO)
(L2 B2 : A2 -> DCPO) :
COPRODUCT (ITM A1 (cst A1 L1) (cst A1 B1)) (ITM A2 (cst A2 L2) (cst A2 B2)) :=
it_coproduct A1 A2 (cst (A1 + A2) (L12 L1 L2)) (cst (A1 + A2) (B12 B1 B2)).
