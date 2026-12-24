(* The trees over a signature, for every domain of values, by one system. *)
From Stdlib Require Import FunctionalExtensionality.
From HO Require Export SysFunctor SumCont.

Unset Implicit Arguments.

(* the isomorphisms of a system map least elements to least elements *)
Section SysBot.

Variable I : Type.
Variable G : I -> PSADM I.

Lemma sys_fold_bot (i : I) :
fonc (Sfold I G i) (@bot (SF I G (ST I G) i)) = @bot (ST I G i).
Proof.
apply antisym; [ | apply @bot_least].
rewrite <- (sys_fold_unfold I G i (@bot (ST I G i))).
apply (continuous_implies_monotonic _ (cont (Sfold I G i))).
apply @bot_least.
Qed.

Lemma sys_unfold_bot (i : I) :
fonc (Sunfold I G i) (@bot (ST I G i)) = @bot (SF I G (ST I G) i).
Proof.
rewrite <- sys_fold_bot. apply sys_unfold_fold.
Qed.

End SysBot.

(* the summands of the binary sum at X *)
Definition ssum_fam (I : Type) (G1 G2 : SADM I) (X : I -> CPO) (b : bool) :
DCPO := sob I (sraw I (if b then G1 else G2)) X.

(* fixed arguments or responses, as domain functors of a family *)
Definition cst (A : Type) (L : A -> DCPO) (a : A) : SADM DCPO :=
sconst DCPO (L a).

(* the trees over a signature: arguments and responses built on the trees *)
Section NTrees.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.

(* an operation node: an operation, its argument and its continuation *)
Definition nnode_adm (D : DCPO) : SADM DCPO :=
sfam DCPO A
  (fun a => sprod DCPO (SL a) (sfun DCPO (SB a) (sproj_p DCPO D))).

(* a tree is undefined, a return or an operation node *)
Definition ntree_padm (D : DCPO) : PSADM DCPO :=
slift_p DCPO (ssum DCPO (sconst DCPO D) (nnode_adm D)).

(* the trees: one unknown for every domain of values *)
Definition NTS : DCPO -> CPO := ST DCPO ntree_padm.

Definition NT (D : DCPO) : CPO := NTS D.

(* the arguments and the responses: they do not depend on the values *)
Definition NL (a : A) : DCPO := sob DCPO (SL a) NTS.
Definition NB (a : A) : DCPO := sob DCPO (SB a) NTS.

Section Values.

Variable D : DCPO.

Definition NFT : CPO := spob DCPO (ntree_padm D) NTS.

Definition NNF (a : A) : DCPO :=
sob DCPO (sprod DCPO (SL a) (sfun DCPO (SB a) (sproj_p DCPO D))) NTS.

Definition NSF : bool -> DCPO :=
ssum_fam DCPO (sconst DCPO D) (nnode_adm D) NTS.

Definition NSD : DCPO := SG_DCPO bool NSF.

Definition tfoldC : CONT NFT (NT D) := Sfold DCPO ntree_padm D.
Definition tunfoldC : CONT (NT D) NFT := Sunfold DCPO ntree_padm D.

(* the undefined tree, a return, and an operation node *)
Definition tbot : NT D := @bot (NT D).

Definition tret (x : D) : NT D := fonc tfoldC (lift (sinl NSF x)).

Definition tnode (a : A) (u : NL a) (k : CONT (NB a) (NT D)) : NT D :=
fonc tfoldC (lift (sinr NSF (sg A NNF a (u, k)))).

Lemma tunfold_bot : fonc tunfoldC tbot = lbot.
Proof.
exact (sys_unfold_bot DCPO ntree_padm D).
Qed.

Lemma tunfold_ret (x : D) : fonc tunfoldC (tret x) = lift (sinl NSF x).
Proof.
exact (sys_unfold_fold DCPO ntree_padm D (lift (sinl NSF x))).
Qed.

Lemma tunfold_node (a : A) (u : NL a) (k : CONT (NB a) (NT D)) :
fonc tunfoldC (tnode a u k) = lift (sinr NSF (sg A NNF a (u, k))).
Proof.
exact (sys_unfold_fold DCPO ntree_padm D _).
Qed.

Lemma tfold_lbot : fonc tfoldC lbot = tbot.
Proof.
exact (sys_fold_bot DCPO ntree_padm D).
Qed.

End Values.

End NTrees.
