From Stdlib Require Import FunctionalExtensionality.
From Domain Require Export UnitInterval.
From HO Require Export DITWp Compat Cost.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.
Local Abbreviation B2 := HO.TreeLib.B2.

(* the Probability signature: one operation, Flip, with probability p *)
Definition ProbSig : SIG :=
esig unit (fun _ => discrete_DCPO Pr) (fun _ => B2).

(* the predicate transformer of Flip, for observations with a mix *)
Section ProbWp.

Variable V : CPO.
Variable mix : Pr -> V -> V -> V.
Hypothesis mix_cont : forall p : Pr,
  is_continuous (P1 := PROD_DCPO V V) (P2 := V)
    (fun xy => mix p (fst xy) (snd xy)).
Variable St : DCPO.

Local Abbreviation SM := (DSN V St).
Local Abbreviation DS := (DSt St).
Local Abbreviation NM := (Logic.Continuation.N V).

Lemma flipN_cont (p : Pr) (s : St) :
is_continuous (P1 := QD V (DS B2)) (P2 := V)
  (fun Q : CONT (DS B2) V => mix p (fonc Q (true, s)) (fonc Q (false, s))).
Proof.
exact (comp_is_continuous (P1 := QD V (DS B2)) (P2 := PROD_DCPO V V) (P3 := V)
  (fun xy => mix p (fst xy) (snd xy))
  (fun Q : CONT (DS B2) V => (fonc Q (true, s), fonc Q (false, s)))
  (mix_cont p)
  (pairing_is_continuous (QD V (DS B2)) V V _ _
     (eval_at_continuous (DS B2) V (true, s))
     (eval_at_continuous (DS B2) V (false, s)))).
Qed.

(* the mix of the postcondition at true and at false, the state unchanged *)
Definition flipN (p : Pr) (s : St) : NM (DS B2) :=
@Build_CONT (QD V (DS B2)) V
  (fun Q : CONT (DS B2) V => mix p (fonc Q (true, s)) (fonc Q (false, s)))
  (flipN_cont p s).

Lemma flipN_continuous (p : Pr) :
is_continuous (P1 := St) (P2 := NM (DS B2)) (flipN p).
Proof.
apply (fonc_enough_for_cont (A := St) (B := QD V (DS B2)) (C := V)).
apply (exp_is_continuous (P := St) (A := CONT (DS B2) V) (B := V)).
intro Q.
exact (comp_is_continuous (P1 := St) (P2 := PROD_DCPO V V) (P3 := V)
  (fun xy => mix p (fst xy) (snd xy))
  (fun s : St => (fonc Q (true, s), fonc Q (false, s)))
  (mix_cont p)
  (pairing_is_continuous St V V _ _
     (comp_is_continuous (P1 := St) (P2 := DS B2) (P3 := V) (fonc Q)
        (fun s => (true, s)) (cont Q) (@is_continuous_pair_snd St B2 true))
     (comp_is_continuous (P1 := St) (P2 := DS B2) (P3 := V) (fonc Q)
        (fun s => (false, s)) (cont Q) (@is_continuous_pair_snd St B2 false)))).
Qed.

Definition flipM (p : Pr) : SM B2 :=
@Build_CONT St (NM (DS B2)) (flipN p) (flipN_continuous p).

(* the generic effect of Flip *)
Definition flip_op (a : unit) :
CONT (sL ProbSig a) (SM (sB ProbSig a)) :=
@Build_CONT (discrete_DCPO Pr) (SM B2) flipM
  (from_discrete_cont (B := SM B2) flipM).

End ProbWp.
