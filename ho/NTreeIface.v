From Stdlib Require Import FunctionalExtensionality ProofIrrelevance Eqdep Arith.
From HO Require Export NTreeBase.

Unset Implicit Arguments.

(* the trees of a system: uniqueness of fold, fusion, bisimulation *)
Section Iface.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Variable D : DCPO.

Local Abbreviation G := (ntree_padm A SL SB D).
Local Abbreviation T := (NT A SL SB D).
Local Abbreviation FT := (NFT A SL SB D).
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).
Local Abbreviation NF := (NNF A SL SB D).
Local Abbreviation SD := (NSD A SL SB D).
Local Abbreviation SF := (NSF A SL SB D).
Local Abbreviation fold := (fonc (tfoldC A SL SB D)).
Local Abbreviation unfold := (fonc (tunfoldC A SL SB D)).
Local Abbreviation tb := (tbot A SL SB D).
Local Abbreviation ret := (tret A SL SB D).
Local Abbreviation node := (tnode A SL SB D).

Local Abbreviation tfold := (tfold A SL SB D).
Local Abbreviation fstep := (fstep A SL SB D).
Local Abbreviation fstep_fun := (fstep_fun A SL SB D).
Local Abbreviation tretC := (tretC A SL SB D).
Local Abbreviation tnodeC := (tnodeC A SL SB D).
Local Abbreviation copy := (copy A SL SB D).
Local Abbreviation copy_id := (copy_id A SL SB D).
Local Abbreviation tree_cases := (tree_cases A SL SB D).
Local Abbreviation TP := (T).
Local Abbreviation CT := (CONT_CPO (TP) (TP)).
Local Abbreviation PS := (fstep TP tretC tnodeC).

(* fold is the only strict continuous function with its equations *)
Section Unique.

Variable Y : CPO.
Variable r : CONT D Y.
Variable g : forall a, CONT (PROD_DCPO (L a) (CONT_DCPO (B a) Y)) Y.
Variable h : CONT T Y.

Hypothesis h_bot : fonc h tb = bot.
Hypothesis h_ret : forall x, fonc h (ret x) = fonc r x.
Hypothesis h_node : forall a (u : L a) (k : CONT (B a) T),
  fonc h (node a u k) = fonc (g a) (u, ccomp h k).

Local Abbreviation FY := (tfold Y r g).
Local Abbreviation CY := (CONT_CPO (TP) (Y)).

Lemma fold_le_h (t : T) : fonc FY t <= fonc h t.
Proof.
revert t.
apply (ffix_ind (X := CY) (fstep Y r g) (fun phi => forall t, fonc phi t <= fonc h t)).
- apply continuous_implies_monotonic. apply fstep_continuous.
- apply (admissible_forall (X := CONT_DCPO T Y)
    (fun t phi => fonc phi t <= fonc h t)).
  intro t. exact (admissible_le (X := CONT_DCPO T Y) (Y := Y)
    (fun phi => fonc phi t) (fonc h t) (eval_at_continuous T Y t)).
- intro t. apply (bot_least (c := Y)).
- intros phi IH t.
  change (fstep_fun Y r g phi t <= fonc h t). unfold fstep_fun.
  destruct (tree_cases t) as [-> | [(x & ->) | (a & u & k & ->)]].
  + rewrite tunfold_bot. apply (bot_least (c := Y)).
  + rewrite tunfold_ret, h_ret. apply refl.
  + rewrite tunfold_node, h_node.
    apply (continuous_implies_monotonic _ (cont (g a))).
    split; [apply refl | ]. intro b. exact (IH (fonc k b)).
Qed.

Lemma h_le_fold (t : T) : fonc h t <= fonc FY t.
Proof.
rewrite <- (copy_id t) at 1.
revert t.
apply (ffix_ind (X := CT) PS (fun psi => forall t, fonc h (fonc psi t) <= fonc FY t)).
- apply continuous_implies_monotonic. apply fstep_continuous.
- apply (admissible_forall (X := CONT_DCPO T TP)
    (fun t psi => fonc h (fonc psi t) <= fonc FY t)).
  intro t. exact (admissible_le (X := CONT_DCPO T TP) (Y := Y)
    (fun psi => fonc h (fonc psi t)) (fonc FY t)
    (comp_is_continuous (P1 := CONT_DCPO T TP) (P2 := TP) (P3 := Y)
       (fonc h) (fun psi : CONT T TP => fonc psi t) (cont h)
       (eval_at_continuous T TP t))).
- intro t. change (fonc h tb <= fonc FY t). rewrite h_bot.
  apply (bot_least (c := Y)).
- intros psi IH t.
  destruct (tree_cases t) as [-> | [(x & ->) | (a & u & k & ->)]].
  + rewrite ps_bot, h_bot. apply (bot_least (c := Y)).
  + rewrite ps_ret, h_ret, tfold_ret. apply refl.
  + rewrite ps_node, h_node, tfold_node.
    apply (continuous_implies_monotonic _ (cont (g a))).
    split; [apply refl | ]. intro b. exact (IH (fonc k b)).
Qed.

Theorem tfold_unique (t : T) : fonc h t = fonc FY t.
Proof.
apply antisym; [apply h_le_fold | apply fold_le_h].
Qed.

End Unique.

(* fusion: a strict function that commutes with the operations commutes with fold *)
Theorem tfold_fusion (Y Y' : CPO) (r : CONT D Y)
(g : forall a, CONT (PROD_DCPO (L a) (CONT_DCPO (B a) Y)) Y)
(r' : CONT D Y') (g' : forall a, CONT (PROD_DCPO (L a) (CONT_DCPO (B a) Y')) Y')
(f : CONT Y Y') :
fonc f bot = bot ->
(forall x, fonc f (fonc r x) = fonc r' x) ->
(forall a (u : L a) (c : CONT (B a) Y),
   fonc f (fonc (g a) (u, c)) = fonc (g' a) (u, ccomp f c)) ->
forall t, fonc f (fonc (tfold Y r g) t) = fonc (tfold Y' r' g') t.
Proof.
intros Hb Hr Hg.
apply (tfold_unique Y' r' g' (ccomp f (tfold Y r g))).
- change (fonc f (fonc (tfold Y r g) tb) = bot).
  now rewrite tfold_bot.
- intro x. change (fonc f (fonc (tfold Y r g) (ret x)) = fonc r' x).
  now rewrite tfold_ret.
- intros a u k. change (fonc f (fonc (tfold Y r g) (node a u k)) =
    fonc (g' a) (u, ccomp (ccomp f (tfold Y r g)) k)).
  rewrite tfold_node, Hg. f_equal. f_equal. now apply CONT_equal.
Qed.

(* bisimilar trees are equal *)
Definition tree_bisim (R : T -> T -> Prop) : Prop :=
forall t t', R t t' ->
  (t = tb /\ t' = tb) \/
  (exists x, t = ret x /\ t' = ret x) \/
  (exists a (u : L a) (k k' : CONT (B a) T),
     t = node a u k /\ t' = node a u k' /\ forall b, R (fonc k b) (fonc k' b)).

Lemma admissible_eq_at (t t' : T) :
admissible (X := CONT_DCPO T TP) (fun psi => fonc psi t = fonc psi t').
Proof.
intros S Hd H.
destruct (eval_at_continuous T TP t S Hd) as (Hd1 & E1).
destruct (eval_at_continuous T TP t' S Hd) as (Hd2 & E2).
change (fonc (lub S Hd) t = fonc (lub S Hd) t').
rewrite E1, E2.
apply (is_lub_unique (P := TP) (fmap S (fun psi : CONT T TP => fonc psi t))).
- apply lub_is_lub.
- apply (is_lub_ext (fmap S (fun psi : CONT T TP => fonc psi t'))).
  + intro y. split; intros (psi & Hpsi & Hy); exists psi;
      (split; [exact Hpsi | rewrite Hy]).
    * symmetry. exact (H psi Hpsi).
    * exact (H psi Hpsi).
  + apply lub_is_lub.
Qed.

Theorem tree_bisim_eq (R : T -> T -> Prop) :
tree_bisim R -> forall t t', R t t' -> t = t'.
Proof.
intros HR t t' Htt.
rewrite <- (copy_id t), <- (copy_id t').
revert t t' Htt.
apply (ffix_ind (X := CT) PS
  (fun psi => forall t t', R t t' -> fonc psi t = fonc psi t')).
- apply continuous_implies_monotonic. apply fstep_continuous.
- apply (admissible_forall (X := CONT_DCPO T TP)
    (fun t psi => forall t', R t t' -> fonc psi t = fonc psi t')).
  intro t.
  apply (admissible_forall (X := CONT_DCPO T TP)
    (fun t' psi => R t t' -> fonc psi t = fonc psi t')).
  intros t' S Hd H HRt.
  apply (admissible_eq_at t t' S Hd). intros psi Hpsi. exact (H psi Hpsi HRt).
- intros t t' _. reflexivity.
- intros psi IH t t' Htt.
  destruct (HR t t' Htt) as [(-> & ->) | [(x & -> & ->) | (a & u & k & k' & -> & -> & Hk)]].
  + reflexivity.
  + reflexivity.
  + rewrite !ps_node. f_equal. apply CONT_equal. extensionality b.
    exact (IH (fonc k b) (fonc k' b) (Hk b)).
Qed.

End Iface.
