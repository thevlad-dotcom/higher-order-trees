From Stdlib Require Import FunctionalExtensionality.
From HO Require Export ITMonad.

Set Implicit Arguments.

Section Triggers.

Variable A : Type.
Variable L : A -> DCPO.
Variable B : A -> DCPO.

Lemma trigger_continuous (a : A) :
is_continuous (P1 := L a) (P2 := IT A L B (B a)) (trigger A L B a).
Proof.
exact (comp_is_continuous (P1 := L a) (P2 := Lab A L (B a))
  (P3 := IT A L B (B a))
  (fun l => NodeC A L B (B a) l
     (sgextC A B (IT A L B (B a)) a (retC A L B (B a))))
  (sg (option A) (LabF A L (B a)) (Some a))
  (NodeC_cont_l A L B (B a)
     (sgextC A B (IT A L B (B a)) a (retC A L B (B a))))
  (sg_continuous (option A) (LabF A L (B a)) (Some a))).
Qed.

Variable M : MONAD.

(* a morphism from the trees, restricted to the triggers *)
Definition on_triggers (theta : MONAD_MORPHISM (ITM A L B) M) (a : A) :
CONT (L a) (M (B a)) :=
mkC (fun u => theta (B a) (trigger A L B a u))
  (comp_is_continuous (P1 := L a) (P2 := IT A L B (B a)) (P3 := M (B a))
     (theta (B a)) (trigger A L B a)
     (@mmor_continuous _ _ theta (B a)) (@trigger_continuous a)).

(* morphisms that agree on the triggers are equal *)
Theorem mmor_eq_on_triggers (theta theta' : MONAD_MORPHISM (ITM A L B) M) :
(forall a u, theta (B a) (trigger A L B a u) =
             theta' (B a) (trigger A L B a u)) ->
forall D t, theta D t = theta' D t.
Proof.
intros H D t.
etransitivity.
- exact (@ITM_free A L B M (on_triggers theta') theta H D t).
- symmetry.
  exact (@ITM_free A L B M (on_triggers theta') theta'
    (fun a u => eq_refl) D t).
Qed.

End Triggers.

(* the trees over the sum of two signatures *)
Section Coprod.

Variable A1 A2 : Type.
Variable L1 B1 : A1 -> DCPO.
Variable L2 B2 : A2 -> DCPO.

Definition L12 (x : A1 + A2) : DCPO :=
match x with inl a => L1 a | inr a => L2 a end.
Definition B12 (x : A1 + A2) : DCPO :=
match x with inl a => B1 a | inr a => B2 a end.

Local Abbreviation T1 := (ITM A1 L1 B1).
Local Abbreviation T2 := (ITM A2 L2 B2).
Local Abbreviation T12 := (ITM (A1 + A2)%type L12 B12).

Definition in_left_hd (a : A1) : CONT (L1 a) (T12 (B1 a)) :=
mkC (trigger (A1 + A2)%type L12 B12 (inl a))
  (@trigger_continuous (A1 + A2)%type L12 B12 (inl a)).

Definition in_right_hd (a : A2) : CONT (L2 a) (T12 (B2 a)) :=
mkC (trigger (A1 + A2)%type L12 B12 (inr a))
  (@trigger_continuous (A1 + A2)%type L12 B12 (inr a)).

Definition free_in_left : MONAD_MORPHISM T1 T12 :=
interp_mor A1 L1 B1 T12 in_left_hd.

Definition free_in_right : MONAD_MORPHISM T2 T12 :=
interp_mor A2 L2 B2 T12 in_right_hd.

Definition copair_hd (M : MONAD) (f : MONAD_MORPHISM T1 M) (g : MONAD_MORPHISM T2 M)
(x : A1 + A2) : CONT (L12 x) (M (B12 x)) :=
match x with
| inl a => on_triggers f a
| inr a => on_triggers g a
end.

Definition free_from_coproduct (M : MONAD)
(f : MONAD_MORPHISM T1 M) (g : MONAD_MORPHISM T2 M) : MONAD_MORPHISM T12 M :=
interp_mor (A1 + A2)%type L12 B12 M (copair_hd f g).

Lemma free_in_left_law (M : MONAD)
(f : MONAD_MORPHISM T1 M) (g : MONAD_MORPHISM T2 M) (D : DCPO) (m1 : T1 D) :
free_from_coproduct f g D (free_in_left D m1) = f D m1.
Proof.
apply (@mmor_eq_on_triggers A1 L1 B1 M
  (mmor_comp (free_from_coproduct f g) free_in_left) f).
intros a u.
change (free_from_coproduct f g (B1 a)
  (free_in_left (B1 a) (trigger A1 L1 B1 a u)) =
  f (B1 a) (trigger A1 L1 B1 a u)).
unfold free_in_left. rewrite interp_mor_trigger.
exact (interp_mor_trigger (A1 + A2)%type L12 B12 M (copair_hd f g) (inl a) u).
Qed.

Lemma free_in_right_law (M : MONAD)
(f : MONAD_MORPHISM T1 M) (g : MONAD_MORPHISM T2 M) (D : DCPO) (m2 : T2 D) :
free_from_coproduct f g D (free_in_right D m2) = g D m2.
Proof.
apply (@mmor_eq_on_triggers A2 L2 B2 M
  (mmor_comp (free_from_coproduct f g) free_in_right) g).
intros a u.
change (free_from_coproduct f g (B2 a)
  (free_in_right (B2 a) (trigger A2 L2 B2 a u)) =
  g (B2 a) (trigger A2 L2 B2 a u)).
unfold free_in_right. rewrite interp_mor_trigger.
exact (interp_mor_trigger (A1 + A2)%type L12 B12 M (copair_hd f g) (inr a) u).
Qed.

Lemma free_from_coproduct_unique (M : MONAD)
(f : MONAD_MORPHISM T1 M) (g : MONAD_MORPHISM T2 M) (h : MONAD_MORPHISM T12 M) :
(forall D m1, h D (free_in_left D m1) = f D m1) ->
(forall D m2, h D (free_in_right D m2) = g D m2) ->
forall D m, free_from_coproduct f g D m = h D m.
Proof.
intros Hf Hg D m. symmetry.
apply (@ITM_free (A1 + A2)%type L12 B12 M (copair_hd f g) h).
intros [a|a] u; cbn [copair_hd].
- change (h (B1 a) (trigger (A1 + A2)%type L12 B12 (inl a) u) =
    f (B1 a) (trigger A1 L1 B1 a u)).
  rewrite <- Hf. f_equal. symmetry.
  exact (interp_mor_trigger A1 L1 B1 T12 in_left_hd a u).
- change (h (B2 a) (trigger (A1 + A2)%type L12 B12 (inr a) u) =
    g (B2 a) (trigger A2 L2 B2 a u)).
  rewrite <- Hg. f_equal. symmetry.
  exact (interp_mor_trigger A2 L2 B2 T12 in_right_hd a u).
Qed.

(* the trees over the sum are the coproduct *)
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
