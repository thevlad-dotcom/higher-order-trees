From Stdlib Require Import FunctionalExtensionality.
From HO Require Export DITWp ITCoprod.
From Logic Require Export Continuation.

Unset Implicit Arguments.

(* the continuation monad, as the state transformer over it with one state *)
Section OneState.

Variable RV : CPO.

Local Abbreviation CM := (N RV).
Local Abbreviation unitSt := Monad.Iter.U.
Local Abbreviation SM1 := (DSN RV unitSt).
Local Abbreviation DS1 := (DSt unitSt).

(* a postcondition at the state s, as a function of the value *)
Definition atS (X : DCPO) (s : unitSt) (q : CONT (DS1 X) RV) : CONT X RV :=
ccomp q (@Build_CONT X (DS1 X) (fun d => (d, s)) (is_continuous_pair_fst s)).

Lemma atS_continuous (X : DCPO) (s : unitSt) :
is_continuous (P1 := QD RV (DS1 X)) (P2 := QD RV X) (atS X s).
Proof.
apply (fonc_enough_for_cont (A := QD RV (DS1 X)) (B := X) (C := RV)).
apply (exp_is_continuous (P := QD RV (DS1 X)) (A := X) (B := RV)).
intro d. exact (eval_at_continuous (DS1 X) RV (d, s)).
Qed.

(* the continuation monad into the state transformer over it *)
Definition to1 (X : DCPO) (x : CM X) : SM1 X :=
@Build_CONT unitSt (CM (DS1 X))
  (fun s => @Build_CONT (QD RV (DS1 X)) RV
     (fun q => fonc (x : CONT (QD RV X) RV) (atS X s q))
     (comp_is_continuous (P1 := QD RV (DS1 X)) (P2 := QD RV X) (P3 := RV)
        (fonc (x : CONT (QD RV X) RV)) (atS X s) (cont x)
        (atS_continuous X s)))
  (from_discrete_cont _).

Lemma to1_continuous (X : DCPO) :
is_continuous (P1 := CM X) (P2 := SM1 X) (to1 X).
Proof.
apply (fonc_enough_for_cont (A := CM X) (B := unitSt) (C := CM (DS1 X))).
apply (exp_is_continuous (P := CM X) (A := unitSt) (B := CM (DS1 X))).
intro s.
apply (fonc_enough_for_cont (A := CM X) (B := QD RV (DS1 X)) (C := RV)).
apply (exp_is_continuous (P := CM X) (A := QD RV (DS1 X)) (B := RV)).
intro q.
exact (eval_at_continuous (QD RV X) RV (atS X s q)).
Qed.

Lemma to1_strict (X : DCPO) : to1 X (bot (c := CM X)) = bot.
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
reflexivity.
Qed.

Lemma to1_ret (X : DCPO) (x : X) : to1 X (ret CM X x) = ret SM1 X x.
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
reflexivity.
Qed.

Lemma to1_bind (X E : DCPO) (m : CM X) (k : CONT X (CM E)) :
to1 E (bind CM X E m k) =
bind SM1 X E (to1 X m)
  (@Build_CONT X (SM1 E) (fun x => to1 E (fonc k x))
    (comp_is_continuous (to1 E) (fonc k) (to1_continuous E) (cont k))).
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
cbn. f_equal. now apply CONT_equal.
Qed.

(* a strict continuous monad morphism *)
Definition to1m : MONAD_MORPHISM CM SM1 :=
@Build_MONAD_MORPHISM CM SM1
  (fun X x => to1 X x) (fun X => to1_continuous X)
  (fun X => to1_strict X) (fun X x => to1_ret X x)
  (fun X E m k => to1_bind X E m k).

(* the value, first component *)
Definition fstC (X : DCPO) : CONT (DS1 X) X :=
@Build_CONT (DS1 X) X fst (fst_is_continuous X unitSt).

(* the postcondition Q on the value, whatever the state *)
Definition post1 (X : DCPO) (Q : CONT X RV) : CONT (DS1 X) RV :=
ccomp Q (fstC X).

(* any interpretation into the continuation monad *)
Section Interp.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).
Variable theta : MONAD_MORPHISM (ITM A SL SB) CM.

(* its effects, with one state *)
Definition op1 (a : A) : CONT (L a) (SM1 (B a)) :=
@Build_CONT (L a) (SM1 (B a))
  (fun u => to1 (B a) (theta (B a) (trigger A SL SB a u)))
  (comp_is_continuous (P1 := L a) (P2 := CM (B a)) (P3 := SM1 (B a))
    (to1 (B a)) (fun u => theta (B a) (trigger A SL SB a u))
    (to1_continuous (B a))
    (comp_is_continuous (P1 := L a) (P2 := IT A SL SB (B a)) (P3 := CM (B a))
      (theta (B a)) (trigger A SL SB a)
      (mmor_continuous theta (B a)) (@trigger_continuous A SL SB a))).

(* the interpretation with one state is theta followed by to1 *)
Theorem dobs_one (X : DCPO) (m : IT A SL SB X) :
dobs RV unitSt A SL SB op1 X m = to1 X (theta X m).
Proof.
symmetry.
apply (ITM_free A SL SB (DSN RV unitSt) op1 (mmor_comp to1m theta)).
intros a u. reflexivity.
Qed.

(* theta gives the weakest precondition with one state *)
Theorem dowp_one (X : DCPO) (m : IT A SL SB X) (Q : CONT X RV) :
dowp RV unitSt A SL SB op1 X m (post1 X Q) tt =
fonc (theta X m : CONT (QD RV X) RV) Q.
Proof.
unfold dowp, dstate_wp, wp. rewrite dobs_one.
change (fonc (theta X m : CONT (QD RV X) RV) (atS X tt (post1 X Q)) =
  fonc (theta X m : CONT (QD RV X) RV) Q).
f_equal. now apply CONT_equal.
Qed.

End Interp.

End OneState.
