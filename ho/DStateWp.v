From Stdlib Require Import FunctionalExtensionality.
From HO Require Export DState.

Unset Implicit Arguments.

(* weakest preconditions when the states form a domain *)
Section DStateLogic.

Variable V : CPO.
Variable St : DCPO.

Local Abbreviation SM := (DSN V St).
Local Abbreviation DS := (DSt St).

Definition dstate_wp (D : DCPO) (m : SM D) (Q : CONT (DS D) V)
(s : St) : V :=
@wp V (DS D) (fonc (m : CONT St (N V (DS D))) s) Q.

Lemma dstate_wp_ret (D : DCPO) (x : D) (Q : CONT (DS D) V) (s : St) :
dstate_wp D (ret SM D x) Q s = fonc Q (x, s).
Proof.
reflexivity.
Qed.

(* the undefined computation gives the least observation *)
Lemma dstate_wp_bot (D : DCPO) (Q : CONT (DS D) V) (s : St) :
dstate_wp D bot Q s = bot.
Proof.
reflexivity.
Qed.

(* the postcondition (x, s) => dstate_wp (k x) Q s *)
Definition dstate_post (D E : DCPO) (k : CONT D (SM E))
(Q : CONT (DS E) V) : CONT (DS D) V :=
@wp_post V (DS D) (DS E) (unc (N V) St D E k) Q.

Lemma dstate_post_apply (D E : DCPO) (k : CONT D (SM E))
(Q : CONT (DS E) V) (x : D) (s : St) :
fonc (dstate_post D E k Q) (x, s) = dstate_wp E (fonc k x) Q s.
Proof.
reflexivity.
Qed.

Lemma dstate_wp_bind (D E : DCPO) (m : SM D) (k : CONT D (SM E))
(Q : CONT (DS E) V) (s : St) :
dstate_wp E (bind SM D E m k) Q s = dstate_wp D m (dstate_post D E k Q) s.
Proof.
reflexivity.
Qed.

Lemma dstate_wp_monotone (D : DCPO) (m : SM D) (Q Q' : CONT (DS D) V)
(s : St) :
(forall p, fonc Q p <= fonc Q' p) -> dstate_wp D m Q s <= dstate_wp D m Q' s.
Proof.
intro HQ.
exact (@wp_monotone V (DS D)
  (fonc (m : CONT St (N V (DS D))) s) Q Q' HQ).
Qed.

End DStateLogic.
