(* Every interpretation in a monad gives one in a continuation monad. *)
From Stdlib Require Import FunctionalExtensionality.
From Monad Require Import Monad.
From Prob Require Import Continuation.
From HO Require Import ITMonad.

Local Coercion cont_fun : CONT >-> Funclass.

Section Embed.

Variable M : MONAD.
Variable A0 : DCPO.

(* the results are computations of M with values in A0 *)
Local Abbreviation R := (M A0).
Local Abbreviation K := (cont_monad R).

(* m is mapped to the function that binds it to a continuation *)
Definition emb_at (D : DCPO) (m : M D) : K D :=
@Build_CONT (CONT_DCPO D R) R (fun k => bind M D A0 m k)
  (bind_continuous_snd M D A0 m).

Lemma emb_at_continuous (D : DCPO) :
is_continuous (P1 := M D) (P2 := K D) (emb_at D).
Proof.
apply (@fonc_enough_for_cont (M D) (CONT_DCPO D R) R (emb_at D)).
apply (@exp_is_continuous (M D) (CONT D R) R).
intro k. exact (bind_continuous_fst M D A0 k).
Qed.

(* the embedding is a strict continuous monad morphism *)
Definition emb : MONAD_MORPHISM M K.
Proof.
refine (@Build_MONAD_MORPHISM M K emb_at emb_at_continuous _ _ _).
- intro D. apply CONT_equal. extensionality k. cbn.
  apply (Monad.bind_strict M).
- intros D x. apply CONT_equal. extensionality k. cbn.
  apply (ret_left M).
- intros D E m k. apply CONT_equal. extensionality q. cbn.
  etransitivity; [apply (Monad.bind_assoc M)|].
  f_equal. now apply CONT_equal.
Defined.

End Embed.

(* with results in M D, applying the embedding to ret gives the computation back *)
Lemma emb_ret (M : MONAD) (D : DCPO) (m : M D) :
fonc (emb M D D m : CONT (CONT_DCPO D (M D)) (M D))
  (mkC (ret M D) (ret_continuous M D)) = m.
Proof.
cbn. apply (ret_right M).
Qed.

(* hence the embedding is injective *)
Lemma emb_injective (M : MONAD) (D : DCPO) (m m' : M D) :
emb M D D m = emb M D D m' -> m = m'.
Proof.
intro H. rewrite <- (emb_ret M D m), <- (emb_ret M D m'). now rewrite H.
Qed.

Section Generic.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).

(* the tree that performs a on u is continuous in u *)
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
Variable A0 : DCPO.
Variable theta : MONAD_MORPHISM (ITM A SL SB) M.

(* the generic effects in the continuation monad given by theta *)
Definition tau_of (a : A) : CONT (L a) (cont_monad (M A0) (B a)) :=
@Build_CONT (L a) (cont_monad (M A0) (B a))
  (fun u => emb M A0 (B a) (theta (B a) (trigger A SL SB a u)))
  (comp_is_continuous (emb M A0 (B a))
    (fun u => theta (B a) (trigger A SL SB a u))
    (mmor_continuous (emb M A0) (B a))
    (comp_is_continuous (theta (B a)) (trigger A SL SB a)
      (mmor_continuous theta (B a)) (trigger_continuous a))).

(* their denotation binds the interpretation by theta to the continuation *)
Theorem interp_tau_of (D : DCPO) (t : IT A SL SB D) :
interp_mor A SL SB (cont_monad (M A0)) tau_of D t =
emb M A0 D (theta D t).
Proof.
symmetry.
apply (ITM_free A SL SB (cont_monad (M A0)) tau_of
  (mmor_comp (emb M A0) theta)).
intros a u. reflexivity.
Qed.

End Generic.

(* same denotation in the continuation monad iff same interpretation by theta *)
Theorem interp_tau_of_iff (A : Type) (SL SB : A -> SADM DCPO) (M : MONAD)
(theta : MONAD_MORPHISM (ITM A SL SB) M) (D : DCPO) (t t' : IT A SL SB D) :
interp_mor A SL SB (cont_monad (M D)) (tau_of A SL SB M D theta) D t =
interp_mor A SL SB (cont_monad (M D)) (tau_of A SL SB M D theta) D t' <->
theta D t = theta D t'.
Proof.
rewrite !interp_tau_of. split.
- apply emb_injective.
- intro H. now rewrite H.
Qed.
