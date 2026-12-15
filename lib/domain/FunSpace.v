From Domain Require Export Cont.

(* the least continuous function into a CPO *)
Section FunSpace.

Variable D : DCPO.
Variable V : CPO.

Definition cont_bot : CONT D V := @bot (CONT_CPO D V).

Lemma cont_bot_least (f : CONT_DCPO D V) :
ord (p := CONT_Poset D V) cont_bot f.
Proof.
exact (@bot_least (CONT_CPO D V) f).
Qed.

End FunSpace.

(* the continuation domain: functions from functions to V *)
Definition CONT2_CPO (D : DCPO) (V : CPO) : CPO :=
CONT_CPO (CONT_DCPO D V) V.
