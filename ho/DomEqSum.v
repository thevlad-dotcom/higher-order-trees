From Stdlib Require Import FunctionalExtensionality.
From HO Require Export DomEqUseG.

(* the sum of two signatures *)
Definition sumF (F G : SIG) : SIG :=
{| sA := (sA F + sA G)%type;
   sL := @L12 (sA F) (sA G) (sL F) (sL G);
   sB := @B12 (sA F) (sA G) (sB F) (sB G) |}.

Unset Implicit Arguments.

(* the equation for the sum of two signatures *)
Section DomEqSum.

Variables A1 A2 : Type.
Variables GL1 GB1 : A1 -> ADM.
Variables GL2 GB2 : A2 -> ADM.
Variable D : DCPO.

Definition GL12 (x : A1 + A2) : ADM :=
match x with inl a => GL1 a | inr a => GL2 a end.
Definition GB12 (x : A1 + A2) : ADM :=
match x with inl a => GB1 a | inr a => GB2 a end.

(* its solution *)
Definition T12 : CPO := GT (A1 + A2) GL12 GB12 D.

(* the two signatures, built on this solution *)
Definition SL1 (a : A1) : DCPO := ob (GL1 a) T12.
Definition SB1 (a : A1) : DCPO := ob (GB1 a) T12.
Definition SL2 (a : A2) : DCPO := ob (GL2 a) T12.
Definition SB2 (a : A2) : DCPO := ob (GB2 a) T12.

Lemma sum_sig_L : GSL (A1 + A2) GL12 T12 = L12 SL1 SL2.
Proof.
extensionality x. now destruct x.
Qed.

Lemma sum_sig_B : GSB (A1 + A2) GB12 T12 = B12 SB1 SB2.
Proof.
extensionality x. now destruct x.
Qed.

(* the trees over the sum signature are the coproduct of the two *)
Theorem sum_coproduct :
exists C : COPRODUCT (ITM A1 SL1 SB1) (ITM A2 SL2 SB2),
  Monad.coproduct C = G_monad (A1 + A2) GL12 GB12 D.
Proof.
exists (it_coproduct SL1 SB1 SL2 SB2).
change (ITM (A1 + A2) (L12 SL1 SL2) (B12 SB1 SB2) =
  ITM (A1 + A2) (GSL (A1 + A2) GL12 T12) (GSB (A1 + A2) GB12 T12)).
now rewrite sum_sig_L, sum_sig_B.
Qed.

(* an interpretation of each effect gives one of the sum *)
Section SumInterp.

Variable M : MONAD.
Variable hd1 : forall a : A1, CONT (SL1 a) (M (SB1 a)).
Variable hd2 : forall a : A2, CONT (SL2 a) (M (SB2 a)).

Local Abbreviation LT := (GSL (A1 + A2) GL12 T12).
Local Abbreviation BT := (GSB (A1 + A2) GB12 T12).

Definition sum_hd (x : A1 + A2) : CONT (LT x) (M (BT x)) :=
match x as x' return CONT (LT x') (M (BT x')) with
| inl a => hd1 a
| inr a => hd2 a
end.

Definition sum_interp : MONAD_MORPHISM (G_monad (A1 + A2) GL12 GB12 D) M :=
interp_mor (A1 + A2) LT BT M sum_hd.

Theorem sum_interp_left (a : A1) (u : SL1 a) :
sum_interp (SB1 a) (trigger (A1 + A2) LT BT (inl a) u) = fonc (hd1 a) u.
Proof.
exact (interp_mor_trigger (A1 + A2) LT BT M sum_hd (inl a) u).
Qed.

Theorem sum_interp_right (a : A2) (u : SL2 a) :
sum_interp (SB2 a) (trigger (A1 + A2) LT BT (inr a) u) = fonc (hd2 a) u.
Proof.
exact (interp_mor_trigger (A1 + A2) LT BT M sum_hd (inr a) u).
Qed.

(* it is the only morphism that interprets both effects so *)
Theorem sum_interp_unique
(theta : MONAD_MORPHISM (G_monad (A1 + A2) GL12 GB12 D) M) :
(forall (a : A1) (u : SL1 a),
  theta (SB1 a) (trigger (A1 + A2) LT BT (inl a) u) = fonc (hd1 a) u) ->
(forall (a : A2) (u : SL2 a),
  theta (SB2 a) (trigger (A1 + A2) LT BT (inr a) u) = fonc (hd2 a) u) ->
forall (E : DCPO) t, theta E t = sum_interp E t.
Proof.
intros H1 H2.
apply (ITM_free (A1 + A2) LT BT M sum_hd theta).
intros [a | a] u; [exact (H1 a u) | exact (H2 a u)].
Qed.

End SumInterp.

End DomEqSum.
