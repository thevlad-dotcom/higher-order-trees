From Stdlib Require Import FunctionalExtensionality.
From HO Require Export DITWp ITCoprod.
From Logic Require Export Continuation.

Unset Implicit Arguments.

(* the continuation monad whose results are functions of the state, *)
(* as the state transformer over the continuation monad *)
Section StateK.

Variable V : CPO.
Variable St : DCPO.

Local Abbreviation RV := (CONT_CPO St V).
Local Abbreviation CM := (N RV).
Local Abbreviation SM := (DSN V St).
Local Abbreviation DS := (DSt St).

(* a postcondition at the value d, as a function of the state *)
Definition atD (X : DCPO) (q : CONT (DS X) V) (d : X) : CONT St V :=
ccomp q (@Build_CONT St (DS X) (fun s => (d, s))
  (@is_continuous_pair_snd St X d)).

Lemma atD_continuous (X : DCPO) (q : CONT (DS X) V) :
is_continuous (P1 := X) (P2 := RV) (atD X q).
Proof.
apply (fonc_enough_for_cont (A := X) (B := St) (C := V)).
apply (exp_is_continuous (P := X) (A := St) (B := V)).
intro s.
exact (comp_is_continuous (P1 := X) (P2 := DS X) (P3 := V) (fonc q)
  (fun d => (d, s)) (cont q) (is_continuous_pair_fst s)).
Qed.

(* a postcondition on values and states, as a continuation *)
Definition curQ (X : DCPO) (q : CONT (DS X) V) : CONT X RV :=
@Build_CONT X RV (atD X q) (atD_continuous X q).

Lemma curQ_continuous (X : DCPO) :
is_continuous (P1 := QD V (DS X)) (P2 := QD RV X) (curQ X).
Proof.
apply (fonc_enough_for_cont (A := QD V (DS X)) (B := X) (C := RV)).
apply (exp_is_continuous (P := QD V (DS X)) (A := X) (B := RV)).
intro d.
apply (fonc_enough_for_cont (A := QD V (DS X)) (B := St) (C := V)).
apply (exp_is_continuous (P := QD V (DS X)) (A := St) (B := V)).
intro s. exact (eval_at_continuous (DS X) V (d, s)).
Qed.

(* a continuation, as a postcondition on values and states *)
Definition uncQ (X : DCPO) (k : CONT X RV) : CONT (DS X) V :=
@Build_CONT (DS X) V (uncurry (fun d s => fonc (fonc k d) s))
  (uncurry_preserves_cont (A := X) (B := St) (C := V)
    (fun d s => fonc (fonc k d) s) (fun d => cont (fonc k d))
    (fun s => comp_is_continuous (P1 := X) (P2 := RV) (P3 := V)
      (fun c : CONT St V => fonc c s) (fonc k)
      (eval_at_continuous St V s) (cont k))).

Lemma uncQ_continuous (X : DCPO) :
is_continuous (P1 := QD RV X) (P2 := QD V (DS X)) (uncQ X).
Proof.
apply (fonc_enough_for_cont (A := QD RV X) (B := DS X) (C := V)).
apply (exp_is_continuous (P := QD RV X) (A := DS X) (B := V)).
intros [d s].
exact (comp_is_continuous (P1 := QD RV X) (P2 := RV) (P3 := V)
  (fun c : CONT St V => fonc c s) (fun k : CONT X RV => fonc k d)
  (eval_at_continuous St V s) (eval_at_continuous X RV d)).
Qed.

Lemma unc_cur (X : DCPO) (q : CONT (DS X) V) : uncQ X (curQ X q) = q.
Proof. apply CONT_equal. extensionality p. destruct p. reflexivity. Qed.

(* the continuation monad into the state transformer *)
Lemma toS_cont_q (X : DCPO) (x : CM X) (s : St) :
is_continuous (P1 := QD V (DS X)) (P2 := V)
  (fun q => fonc (fonc (x : CONT (QD RV X) RV) (curQ X q)) s).
Proof.
exact (comp_is_continuous (P1 := QD V (DS X)) (P2 := RV) (P3 := V)
  (fun c : CONT St V => fonc c s)
  (fun q => fonc (x : CONT (QD RV X) RV) (curQ X q))
  (eval_at_continuous St V s)
  (comp_is_continuous (P1 := QD V (DS X)) (P2 := QD RV X) (P3 := RV)
    (fonc (x : CONT (QD RV X) RV)) (curQ X) (cont x) (curQ_continuous X))).
Qed.

Definition toSN (X : DCPO) (x : CM X) (s : St) : N V (DS X) :=
@Build_CONT (QD V (DS X)) V
  (fun q => fonc (fonc (x : CONT (QD RV X) RV) (curQ X q)) s)
  (toS_cont_q X x s).

Lemma toSN_continuous (X : DCPO) (x : CM X) :
is_continuous (P1 := St) (P2 := N V (DS X)) (toSN X x).
Proof.
apply (fonc_enough_for_cont (A := St) (B := QD V (DS X)) (C := V)).
apply (exp_is_continuous (P := St) (A := CONT (DS X) V) (B := V)).
intro q. exact (cont (fonc (x : CONT (QD RV X) RV) (curQ X q))).
Qed.

Definition toS (X : DCPO) (x : CM X) : SM X :=
@Build_CONT St (N V (DS X)) (toSN X x) (toSN_continuous X x).

Lemma toS_continuous (X : DCPO) :
is_continuous (P1 := CM X) (P2 := SM X) (toS X).
Proof.
apply (fonc_enough_for_cont (A := CM X) (B := St) (C := N V (DS X))).
apply (exp_is_continuous (P := CM X) (A := St) (B := N V (DS X))).
intro s.
apply (fonc_enough_for_cont (A := CM X) (B := QD V (DS X)) (C := V)).
apply (exp_is_continuous (P := CM X) (A := CONT (DS X) V) (B := V)).
intro q.
exact (comp_is_continuous (P1 := CM X) (P2 := RV) (P3 := V)
  (fun c : CONT St V => fonc c s)
  (fun x : CONT (QD RV X) RV => fonc x (curQ X q))
  (eval_at_continuous St V s) (eval_at_continuous (QD RV X) RV (curQ X q))).
Qed.

Lemma toS_strict (X : DCPO) : toS X (bot (c := CM X)) = bot.
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
reflexivity.
Qed.

Lemma toS_ret (X : DCPO) (x : X) : toS X (ret CM X x) = ret SM X x.
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
reflexivity.
Qed.

Lemma toS_bind (X E : DCPO) (m : CM X) (k : CONT X (CM E)) :
toS E (bind CM X E m k) =
bind SM X E (toS X m)
  (@Build_CONT X (SM E) (fun x => toS E (fonc k x))
    (comp_is_continuous (toS E) (fonc k) (toS_continuous E) (cont k))).
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
cbn. apply (f_equal (fun c : CONT St V => fonc c s)). f_equal.
apply CONT_equal. extensionality d.
apply CONT_equal. extensionality s'. reflexivity.
Qed.

(* a strict continuous monad morphism *)
Definition toSm : MONAD_MORPHISM CM SM :=
@Build_MONAD_MORPHISM CM SM
  (fun X x => toS X x) (fun X => toS_continuous X)
  (fun X => toS_strict X) (fun X x => toS_ret X x)
  (fun X E m k => toS_bind X E m k).

(* the state transformer into the continuation monad *)
Lemma fromS_cont_s (X : DCPO) (m : SM X) (k : CONT X RV) :
is_continuous (P1 := St) (P2 := V)
  (fun s => fonc (fonc (m : CONT St (N V (DS X))) s : CONT (QD V (DS X)) V)
     (uncQ X k)).
Proof.
exact (comp_is_continuous (P1 := St) (P2 := N V (DS X)) (P3 := V)
  (fun c : CONT (QD V (DS X)) V => fonc c (uncQ X k))
  (fonc (m : CONT St (N V (DS X))))
  (eval_at_continuous (QD V (DS X)) V (uncQ X k))
  (cont (m : CONT St (N V (DS X))))).
Qed.

Definition fromSK (X : DCPO) (m : SM X) (k : CONT X RV) : RV :=
@Build_CONT St V
  (fun s => fonc (fonc (m : CONT St (N V (DS X))) s : CONT (QD V (DS X)) V)
     (uncQ X k))
  (fromS_cont_s X m k).

Lemma fromSK_continuous (X : DCPO) (m : SM X) :
is_continuous (P1 := QD RV X) (P2 := RV) (fromSK X m).
Proof.
apply (fonc_enough_for_cont (A := QD RV X) (B := St) (C := V)).
apply (exp_is_continuous (P := QD RV X) (A := St) (B := V)).
intro s.
exact (comp_is_continuous (P1 := QD RV X) (P2 := QD V (DS X)) (P3 := V)
  (fonc (fonc (m : CONT St (N V (DS X))) s : CONT (QD V (DS X)) V))
  (uncQ X)
  (cont (fonc (m : CONT St (N V (DS X))) s : CONT (QD V (DS X)) V))
  (uncQ_continuous X)).
Qed.

Definition fromS (X : DCPO) (m : SM X) : CM X :=
@Build_CONT (QD RV X) RV (fromSK X m) (fromSK_continuous X m).

Lemma fromS_continuous (X : DCPO) :
is_continuous (P1 := SM X) (P2 := CM X) (fromS X).
Proof.
apply (fonc_enough_for_cont (A := SM X) (B := QD RV X) (C := RV)).
apply (exp_is_continuous (P := SM X) (A := CONT X RV) (B := RV)).
intro k.
apply (fonc_enough_for_cont (A := SM X) (B := St) (C := V)).
apply (exp_is_continuous (P := SM X) (A := St) (B := V)).
intro s.
exact (comp_is_continuous (P1 := SM X) (P2 := N V (DS X)) (P3 := V)
  (fun c : CONT (QD V (DS X)) V => fonc c (uncQ X k))
  (fun m : CONT St (N V (DS X)) => fonc m s)
  (eval_at_continuous (QD V (DS X)) V (uncQ X k))
  (eval_at_continuous St (N V (DS X)) s)).
Qed.

Definition fromSC (X : DCPO) : CONT (SM X) (CM X) :=
@Build_CONT (SM X) (CM X) (fromS X) (fromS_continuous X).

Lemma toS_fromS (X : DCPO) (m : SM X) : toS X (fromS X m) = m.
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
change (fonc (fonc (m : CONT St (N V (DS X))) s : CONT (QD V (DS X)) V)
  (uncQ X (curQ X q)) =
  fonc (fonc (m : CONT St (N V (DS X))) s : CONT (QD V (DS X)) V) q).
rewrite unc_cur. reflexivity.
Qed.

(* any interpretation into this continuation monad *)
Section Interp.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).
Variable theta : MONAD_MORPHISM (ITM A SL SB) CM.

(* its effects, with the state *)
Definition opS (a : A) : CONT (L a) (SM (B a)) :=
@Build_CONT (L a) (SM (B a))
  (fun u => toS (B a) (theta (B a) (trigger A SL SB a u)))
  (comp_is_continuous (P1 := L a) (P2 := CM (B a)) (P3 := SM (B a))
    (toS (B a)) (fun u => theta (B a) (trigger A SL SB a u))
    (toS_continuous (B a))
    (comp_is_continuous (P1 := L a) (P2 := IT A SL SB (B a)) (P3 := CM (B a))
      (theta (B a)) (trigger A SL SB a)
      (mmor_continuous theta (B a)) (@trigger_continuous A SL SB a))).

(* the interpretation with the state is theta followed by toS *)
Theorem dobs_S (X : DCPO) (m : IT A SL SB X) :
dobs V St A SL SB opS X m = toS X (theta X m).
Proof.
symmetry.
apply (ITM_free A SL SB (DSN V St) opS (mmor_comp toSm theta)).
intros a u. reflexivity.
Qed.

(* theta gives the weakest precondition with the state *)
Theorem dowp_S (X : DCPO) (m : IT A SL SB X) (Q : CONT (DS X) V) (s : St) :
dowp V St A SL SB opS X m Q s =
fonc (fonc (theta X m : CONT (QD RV X) RV) (curQ X Q)) s.
Proof.
unfold dowp, dstate_wp, wp. rewrite dobs_S. reflexivity.
Qed.

End Interp.

End StateK.
