(* Effect signatures, and a store of trees, as signatures of the new trees. *)
From HO Require Export ITMonad.

Unset Implicit Arguments.

(* an effect signature: the arguments and responses are fixed DCPOs *)
Section Effect.

Variable A : Type.
Variables L B : A -> DCPO.

Definition eL (a : A) : SADM DCPO := sconst DCPO (L a).
Definition eB (a : A) : SADM DCPO := sconst DCPO (B a).

Lemma eff_arg (a : A) : NL A eL eB a = L a.
Proof. reflexivity. Qed.

Lemma eff_res (a : A) : NB A eL eB a = B a.
Proof. reflexivity. Qed.

End Effect.

(* a store that holds a tree with values in d *)
Section Store.

Variable d : DCPO.

Inductive sop : Type := Put | Get.

(* Put takes a tree, Get returns a tree *)
Definition stL (o : sop) : SADM DCPO :=
match o with Put => sproj DCPO d | Get => sconst DCPO U end.

Definition stB (o : sop) : SADM DCPO :=
match o with Put => sconst DCPO U | Get => sproj DCPO d end.

Local Abbreviation T := (IT sop stL stB).

(* the arguments of Put and the responses of Get are the trees themselves *)
Lemma put_arg : NL sop stL stB Put = T d.
Proof. reflexivity. Qed.

Lemma get_res : NB sop stL stB Get = T d.
Proof. reflexivity. Qed.

(* storing a tree, and fetching the stored tree *)
Definition put (t : T d) : T U := trigger sop stL stB Put t.

Definition get : T (T d) := trigger sop stL stB Get tt.

(* fetch the stored tree and continue as it *)
Definition run : T d := fonc (bindC sop stL stB (T d) d (idC (T d))) get.

(* a tree that stores the tree that runs the stored tree *)
Definition put_run : T U := put run.

(* the stored tree is the argument of the node, unchanged *)
Lemma put_node (t : T d) :
put t = vis sop stL stB U Put t
  (sgextC sop (NB sop stL stB) (T U) Put (retC sop stL stB U)).
Proof. reflexivity. Qed.

End Store.
