From Stdlib Require Import Lra Reals.
From Domain Require Export ENNReal.
From Prob Require Export Continuation.
From HO Require Export Compat Free ITCoprod.

Unset Implicit Arguments.

(* costs: the nonnegative real numbers and infinity *)
Definition KV : CPO := ENNReal_CPO.

Lemma hp : (0 <= 1 / 2 <= 1)%R. Proof. lra. Qed.

(* the average of two costs *)
Definition mixK (a b : KV) : KV := @er_mix (1 / 2)%R hp a b.

Lemma mixK_cont :
is_continuous (P1 := PROD_DCPO KV KV) (P2 := KV)
  (fun p => mixK (fst p) (snd p)).
Proof.
exact (@er_mix_cont_pair (1 / 2)%R hp).
Qed.

(* the continuation monad on costs *)
Definition KM : MONAD := cont_monad KV.
