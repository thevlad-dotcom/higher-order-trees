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

(* the Writer signature: write a number *)
Definition WriterSig : SIG :=
esig unit (fun _ => discrete_DCPO nat) (fun _ => U).

Definition write (R : DCPO) (n : nat) (m : Compat.itree WriterSig R) :
Compat.itree WriterSig R :=
impureC WriterSig R tt n (cstC U (Compat.itree WriterSig R) m).

Lemma write_continuous (R : DCPO) (n : nat) :
is_continuous (P1 := Compat.itree WriterSig R) (P2 := Compat.itree WriterSig R)
  (write R n).
Proof.
exact (comp_is_continuous (P1 := Compat.itree WriterSig R)
  (P2 := CONT_DCPO U (Compat.itree WriterSig R))
  (P3 := Compat.itree WriterSig R)
  (impureC WriterSig R tt n) (cstC U (Compat.itree WriterSig R))
  (impureC_continuous_k WriterSig R tt n)
  (cstC_continuous U (Compat.itree WriterSig R))).
Qed.

(* the Syracuse step *)
Definition syr (n : nat) : nat := if Nat.even n then Nat.div2 n else 3 * n + 1.
