From Stdlib Require Import FunctionalExtensionality.
From HO Require Export DomainFunctor DomEqGen.

Unset Implicit Arguments.

(* the solution of X = G X, for a construction G with a least element *)
Section Solution.

Variable G : PADM.

Definition solT : CPO := gT (pob G) (ar G).

Definition sfoldC : CONT (pob G solT) solT := gfoldC (pob G) (ar G) (ar_comp G).

Definition sunfoldC : CONT solT (pob G solT) := gunfoldC (pob G) (ar G) (ar_comp G).

Theorem sfold_unfold (t : solT) : fonc sfoldC (fonc sunfoldC t) = t.
Proof.
exact (gfold_unfold (pob G) (ar G) (ar_comp G) t).
Qed.

Theorem sunfold_fold (s : pob G solT) : fonc sunfoldC (fonc sfoldC s) = s.
Proof.
exact (gunfold_fold (pob G) (ar G) (ar_comp G) (ar_lub G) s).
Qed.

(* the isomorphism maps the least element to the least element *)
Lemma sfold_bot : fonc sfoldC (@bot (pob G solT)) = @bot solT.
Proof.
apply antisym; [ | apply @bot_least].
rewrite <- (sfold_unfold (@bot solT)).
apply (continuous_implies_monotonic _ (cont sfoldC)).
apply @bot_least.
Qed.

Lemma sunfold_bot : fonc sunfoldC (@bot solT) = @bot (pob G solT).
Proof.
rewrite <- sfold_bot. apply sunfold_fold.
Qed.

End Solution.

(* the trees over a signature over a parameter, by one equation *)
Section Trees.

Variable A : Type.
Variables GL GB : A -> ADM.
Variable D : DCPO.

(* an operation node: an operation, its argument and its continuation *)
Definition node_adm : ADM :=
fam_adm A (fun a => prod_adm (GL a) (fun_adm (GB a) par_padm)).

(* a tree is undefined, a return or an operation node *)
Definition tree_padm : PADM := lift_padm (sum_adm (const_adm D) node_adm).

(* the trees: the solution of X = (D + sum of L a X * [B a X -> X]) lifted *)
Definition TS : CPO := solT tree_padm.

Local Abbreviation FT := (pob tree_padm TS).
Local Abbreviation LS := (fun a => ob (GL a) TS).
Local Abbreviation BS := (fun a => ob (GB a) TS).
Local Abbreviation SF := (sum_fam (const_adm D) node_adm TS).

Definition tfoldC : CONT FT TS := sfoldC tree_padm.
Definition tunfoldC : CONT TS FT := sunfoldC tree_padm.

(* the undefined tree, a return, and an operation node *)
Definition tbot : TS := @bot TS.

Definition tret (x : D) : TS := fonc tfoldC (lift (sinl SF x)).

Definition tnode (a : A) (u : LS a) (k : CONT (BS a) TS) : TS :=
fonc tfoldC (lift (sinr SF (sg A (fun a => ob (prod_adm (GL a)
  (fun_adm (GB a) par_padm)) TS) a (u, k)))).

Lemma tunfold_bot : fonc tunfoldC tbot = lbot.
Proof.
exact (sunfold_bot tree_padm).
Qed.

Lemma tunfold_ret (x : D) : fonc tunfoldC (tret x) = lift (sinl SF x).
Proof.
exact (sunfold_fold tree_padm (lift (sinl SF x))).
Qed.

Lemma tunfold_node (a : A) (u : LS a) (k : CONT (BS a) TS) :
fonc tunfoldC (tnode a u k) =
lift (sinr SF (sg A (fun a => ob (prod_adm (GL a)
  (fun_adm (GB a) par_padm)) TS) a (u, k))).
Proof.
exact (sunfold_fold tree_padm _).
Qed.

End Trees.

(* the trees over a signature: the arguments and responses are fixed *)
Definition ftree_TS (A : Type) (L B : A -> DCPO) (D : DCPO) : CPO :=
TS A (fun a => const_adm (L a)) (fun a => const_adm (B a)) D.
