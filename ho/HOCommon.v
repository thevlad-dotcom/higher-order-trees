From Stdlib Require Import FunctionalExtensionality.
From HO Require Export Cases.

Unset Implicit Arguments.

(* a constant continuous function *)
Definition cstC (X Y : DCPO) (y : Y) : CONT X Y :=
@Build_CONT X Y (fun _ => y) (cst_is_continuous (P1 := X) (P2 := Y) y).

Lemma cstC_continuous (X Y : DCPO) :
is_continuous (P1 := Y) (P2 := CONT_DCPO X Y) (cstC X Y).
Proof.
apply (fonc_enough_for_cont (A := Y) (B := X) (C := Y)).
apply (exp_is_continuous (P := Y) (A := X) (B := Y)).
intro x. exact (id_is_continuous (P := Y)).
Qed.

(* output events: print a number *)
Definition OutSig : SIG :=
{| sA := unit; sL := fun _ => discrete_DCPO nat; sB := fun _ => U |}.

Definition print (R : DCPO) (n : nat) (m : Compat.itree OutSig R) :
Compat.itree OutSig R :=
impureC OutSig R tt n (cstC U (Compat.itree OutSig R) m).

Lemma print_continuous (R : DCPO) (n : nat) :
is_continuous (P1 := Compat.itree OutSig R) (P2 := Compat.itree OutSig R)
  (print R n).
Proof.
exact (comp_is_continuous (P1 := Compat.itree OutSig R)
  (P2 := CONT_DCPO U (Compat.itree OutSig R))
  (P3 := Compat.itree OutSig R)
  (impureC OutSig R tt n) (cstC U (Compat.itree OutSig R))
  (impureC_continuous_k OutSig R tt n)
  (cstC_continuous U (Compat.itree OutSig R))).
Qed.

(* the Syracuse step *)
Definition syr (n : nat) : nat := if Nat.even n then Nat.div2 n else 3 * n + 1.
