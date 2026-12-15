From Stdlib Require Import Classical FunctionalExtensionality
 ProofIrrelevance Eqdep.
From HO Require Export TreeAlpha SumCont.

(* extension by the least element of a function on one summand *)
Section SgExt.

Variable A : Type.
Variable B : A -> DCPO.
Variable Y : CPO.

Definition sgext (a : A) (k : B a -> Y) (x : SG A B) : Y :=
match oracle (a = projT1 x) with
| left e => k (eq_rect_r (fun a => B a) (projT2 x) e)
| right _ => bot
end.

Lemma sgext_at (a : A) (k : B a -> Y) (b : B a) :
sgext a k (sg A B a b) = k b.
Proof.
unfold sgext, sg. cbn [projT1 projT2].
destruct (oracle (a = a)) as [e | ne]; [|now elim ne].
now rewrite (proof_irrelevance _ e eq_refl).
Qed.

Lemma sgext_continuous (a : A) (k : B a -> Y) :
is_continuous (P1 := B a) (P2 := Y) k ->
is_continuous (P1 := SG_DCPO A B) (P2 := Y) (sgext a k).
Proof.
intro Hk. apply sg_case_continuous. intro a'.
unfold sgext, sg. cbn [projT1 projT2].
destruct (oracle (a = a')) as [e | ne].
- destruct e. exact Hk.
- apply (cst_is_continuous (P1 := B a') (P2 := Y)).
Qed.

End SgExt.

(* interaction trees with ordered arguments and ordered responses *)
Section ITree.

(* operations, their arguments and their responses *)
Variable A : Type.
Variable L : A -> DCPO.
Variable B : A -> DCPO.

Local Coercion cont_fun : CONT >-> Funclass.

Definition LabF (D : DCPO) (o : option A) : DCPO :=
match o with None => D | Some a => (L a) end.

Definition Lab (D : DCPO) : DCPO := SG_DCPO (option A) (LabF D).
Definition Pos : DCPO := SG_DCPO A (fun a => B a).

(* a response results an operation with the same name *)
Definition ok (D : DCPO) (l : Lab D) (x : Pos) : Prop :=
projT1 l = Some (projT1 x).

(* the trees: the solution of one equation, arguments and responses fixed *)
Definition IT (D : DCPO) : CPO :=
TS A (fun a => const_adm (L a)) (fun a => const_adm (B a)) D.

Local Abbreviation cL := (fun a : A => const_adm (L a)).
Local Abbreviation cB := (fun a : A => const_adm (B a)).
Local Abbreviation SD D :=
  (ob (sum_adm (const_adm D) (node_adm A cL cB)) (IT D)).
Local Abbreviation NF D :=
  (fun a => ob (prod_adm (cL a) (fun_adm (cB a) par_padm)) (IT D)).
Local Abbreviation SF D :=
  (sum_fam (const_adm D) (node_adm A cL cB) (IT D)).
Local Abbreviation unf D := (fonc (tunfoldC A cL cB D)).

(* the embedding of the responses of a in all responses *)
Definition sgC (a : A) : CONT (B a) Pos :=
@Build_CONT (B a) Pos (sg A (fun a => B a) a)
  (sg_continuous A (fun a => B a) a).

(* a function on the responses of a, as a function on all responses *)
Definition sgextC (Y : CPO) (a : A) (k : CONT (B a) Y) : CONT Pos Y :=
@Build_CONT Pos Y (sgext A (fun a => B a) Y a (fonc k))
  (sgext_continuous A (fun a => B a) Y a (fonc k) (cont k)).

Section Ops.

Variable D : DCPO.

(* the label of an unfolded tree *)
Definition root_fun (s : SD D) : Lab D :=
scase (SF D) (Lab D) (sg (option A) (LabF D) None)
  (fun p => sg (option A) (LabF D) (Some (projT1 p)) (fst (projT2 p))) s.

Lemma root_fun_continuous :
is_continuous (P1 := SD D) (P2 := Lab D) root_fun.
Proof.
apply (scase_is_continuous (SF D) (Lab D)).
- exact (sg_continuous (option A) (LabF D) None).
- apply (sg_case_continuous A (NF D) (Lab D)). intro a.
  exact (comp_is_continuous (P1 := NF D a) (P2 := L a) (P3 := Lab D)
    (sg (option A) (LabF D) (Some a)) fst
    (sg_continuous (option A) (LabF D) (Some a))
    (fst_is_continuous (L a) (CONT_DCPO (B a) (IT D)))).
Qed.

Definition root_funC : CONT (SD D) (Lab D) :=
@Build_CONT (SD D) (Lab D) root_fun root_fun_continuous.

(* the root of a tree: its label, if it has one *)
Definition Root (t : IT D) : LIFT (Lab D) :=
lmap_fun (SD D) (Lab D) root_funC (unf D t).

Lemma Root_continuous :
is_continuous (P1 := IT D) (P2 := LIFT_DCPO (Lab D)) Root.
Proof.
exact (comp_is_continuous (P1 := IT D) (P2 := LIFT_DCPO (SD D))
  (P3 := LIFT_DCPO (Lab D)) (lmap_fun (SD D) (Lab D) root_funC) (unf D)
  (lmap_continuous (SD D) (Lab D) root_funC) (cont (tunfoldC A cL cB D))).
Qed.

(* the subtree at a response *)
Definition kid_case (x : Pos) (s : SD D) : IT D :=
scase (SF D) (IT D) (fun _ => bot)
  (fun p => sgext A (fun a => B a) (IT D) (projT1 p) (fonc (snd (projT2 p))) x) s.

Lemma kid_case_continuous (x : Pos) :
is_continuous (P1 := SD D) (P2 := IT D) (kid_case x).
Proof.
apply (scase_is_continuous (SF D) (IT D)).
- apply (cst_is_continuous (P1 := D) (P2 := IT D)).
- apply (sg_case_continuous A (NF D) (IT D)). intro a.
  unfold sgext, sg. cbn [projT1 projT2].
  destruct (oracle (a = projT1 x)) as [e | ne].
  + exact (comp_is_continuous (P1 := NF D a) (P2 := CONT_DCPO (B a) (IT D))
      (P3 := IT D) (fun c : CONT (B a) (IT D) => fonc c
        (eq_rect_r (fun a => B a) (projT2 x) e)) snd
      (eval_at_continuous (B a) (IT D) _)
      (snd_is_continuous (L a) (CONT_DCPO (B a) (IT D)))).
  + apply (cst_is_continuous (P1 := NF D a) (P2 := IT D)).
Qed.

Definition Kid (t : IT D) (x : Pos) : IT D :=
sext (SD D) (IT D) (kid_case x) (unf D t).

Lemma Kid_continuous_tree (x : Pos) :
is_continuous (P1 := IT D) (P2 := IT D) (fun t => Kid t x).
Proof.
exact (comp_is_continuous (P1 := IT D) (P2 := LIFT_DCPO (SD D)) (P3 := IT D)
  (sext (SD D) (IT D) (kid_case x)) (unf D)
  (sext_continuous (SD D) (IT D) (kid_case x)
     (kid_case_continuous x))
  (cont (tunfoldC A cL cB D))).
Qed.

Lemma Kid_continuous (t : IT D) :
is_continuous (P1 := Pos) (P2 := IT D) (Kid t).
Proof.
unfold Kid. destruct (unf D t) as [([ | ] & p) | ]; cbn [sext kid_case scase].
- apply (cst_is_continuous (P1 := Pos) (P2 := IT D)).
- exact (sgext_continuous A (fun a => B a) (IT D) (projT1 p)
    (fonc (snd (projT2 p))) (cont (snd (projT2 p)))).
- apply (cst_is_continuous (P1 := Pos) (P2 := IT D)).
Qed.

(* the node with a label and a continuous function on the responses *)
Definition Node (l : Lab D) (K : Pos -> IT D)
(HK : is_continuous (P1 := Pos) (P2 := IT D) K) : IT D :=
match l with
| existT _ o v =>
    match o return LabF D o -> IT D with
    | None => fun x => tret A cL cB D x
    | Some a => fun u =>
        tnode A cL cB D a u (ccomp (@Build_CONT Pos (IT D) K HK) (sgC a))
    end v
end.

Definition NodeC (l : Lab D) (k : CONT Pos (IT D)) : IT D :=
Node l (fonc k) (cont k).

Lemma Root_NodeC (l : Lab D) (k : CONT Pos (IT D)) :
Root (NodeC l k) = lift l.
Proof.
destruct l as ([a|] & v); unfold Root, NodeC, Node.
- rewrite tunfold_node. reflexivity.
- rewrite tunfold_ret. reflexivity.
Qed.

Lemma Root_Node (l : Lab D) (K : Pos -> IT D) HK :
Root (Node l K HK) = lift l.
Proof.
exact (Root_NodeC l (@Build_CONT Pos (IT D) K HK)).
Qed.

Lemma Kid_Node (l : Lab D) (K : Pos -> IT D) HK (x : Pos) :
ok D l x -> Kid (Node l K HK) x = K x.
Proof.
destruct l as ([a|] & v); intro Hok; [ | discriminate Hok].
destruct x as (a' & b). unfold ok in Hok. cbn in Hok.
injection Hok as <-.
unfold Kid, Node. rewrite tunfold_node.
cbn [sext kid_case scase sinr projT1 projT2 snd].
exact (sgext_at A (fun a => B a) (IT D) a _ b).
Qed.

Lemma NodeC_ext (l : Lab D) (k k' : CONT Pos (IT D)) :
(forall x, ok D l x -> fonc k x = fonc k' x) -> NodeC l k = NodeC l k'.
Proof.
destruct l as ([a|] & v); intro H; cbn [NodeC Node]; [ | reflexivity].
f_equal. apply CONT_equal. extensionality b.
apply H. reflexivity.
Qed.

Lemma NodeC_cont_k (l : Lab D) :
is_continuous (P1 := CONT_DCPO Pos (IT D)) (P2 := IT D) (NodeC l).
Proof.
destruct l as ([a|] & v); cbn [NodeC Node].
- exact (comp_is_continuous (P1 := CONT_DCPO Pos (IT D))
    (P2 := PROD_DCPO (L a) (CONT_DCPO (B a) (IT D))) (P3 := IT D)
    (fonc (tnodeC A cL cB D a)) (fun k => (v, ccomp k (sgC a)))
    (cont (tnodeC A cL cB D a))
    (pairing_is_continuous (CONT_DCPO Pos (IT D)) (L a)
       (CONT_DCPO (B a) (IT D)) (fun _ => v) (fun k => ccomp k (sgC a))
       (cst_is_continuous (P1 := CONT_DCPO Pos (IT D)) (P2 := L a) v)
       (ccomp_continuous_fst (B a) Pos (IT D) (sgC a)))).
- apply (cst_is_continuous (P1 := CONT_DCPO Pos (IT D)) (P2 := IT D)).
Qed.

Lemma NodeC_cont_l (k : CONT Pos (IT D)) :
is_continuous (P1 := Lab D) (P2 := IT D) (fun l => NodeC l k).
Proof.
apply (sg_case_continuous (option A) (LabF D) (IT D)).
intros [a|]; unfold sg; cbn [NodeC Node].
- exact (comp_is_continuous (P1 := L a)
    (P2 := PROD_DCPO (L a) (CONT_DCPO (B a) (IT D))) (P3 := IT D)
    (fonc (tnodeC A cL cB D a)) (fun u => (u, ccomp k (sgC a)))
    (cont (tnodeC A cL cB D a))
    (pairing_is_continuous (L a) (L a) (CONT_DCPO (B a) (IT D))
       (fun u => u) (fun _ => ccomp k (sgC a)) (id_is_continuous (P := L a))
       (cst_is_continuous (P1 := L a) (P2 := CONT_DCPO (B a) (IT D)) _))).
- exact (tret_continuous A cL cB D).
Qed.

Lemma Root_bot : Root bot = lbot.
Proof.
unfold Root. change (unf D (tbot A cL cB D)) with
  (fonc (tunfoldC A cL cB D) (tbot A cL cB D)).
rewrite tunfold_bot. reflexivity.
Qed.

(* a tree without a root is the least tree *)
Lemma no_root_bot (t : IT D) : Root t = lbot -> t = bot.
Proof.
intro Hr.
destruct (tree_cases A cL cB D t) as [-> | [(x & ->) | (a & u & k & ->)]].
- reflexivity.
- unfold Root in Hr. rewrite tunfold_ret in Hr. discriminate Hr.
- unfold Root in Hr. rewrite tunfold_node in Hr. discriminate Hr.
Qed.

(* a tree with a root is the node of its subtrees *)
Lemma root_Node (t : IT D) (l : Lab D) :
Root t = lift l -> t = Node l (Kid t) (Kid_continuous t).
Proof.
intro Hr.
destruct (tree_cases A cL cB D t) as [-> | [(x & ->) | (a & u & k & ->)]].
- unfold Root in Hr. rewrite tunfold_bot in Hr. discriminate Hr.
- unfold Root in Hr. rewrite tunfold_ret in Hr. injection Hr as <-.
  reflexivity.
- unfold Root in Hr. rewrite tunfold_node in Hr. injection Hr as <-.
  unfold Node, sg. cbv beta iota. f_equal.
  apply CONT_equal. extensionality b.
  change (fonc k b = Kid (tnode A cL cB D a u k) (sg A (fun a => B a) a b)).
  unfold Kid. rewrite tunfold_node.
  cbn [sext kid_case scase sinr projT1 projT2 snd].
  symmetry. exact (sgext_at A (fun a => B a) (IT D) a _ b).
Qed.

End Ops.

(* two continuous functions are equal on directed lubs where they agree *)
Lemma admissible_eq_cont (X : DCPO) (Y : DCPO) (h1 h2 : X -> Y) :
is_continuous h1 -> is_continuous h2 -> admissible (fun x => h1 x = h2 x).
Proof.
intros H1 H2 S Hd H.
destruct (H1 S Hd) as (Hd1 & E1). destruct (H2 S Hd) as (Hd2 & E2).
rewrite E1, E2.
apply (is_lub_unique (fmap S h1)); [apply lub_is_lub | ].
apply (is_lub_ext (fmap S h2)); [ | apply lub_is_lub].
intro y. split; intros (x & Hx & Hy); exists x; split; auto; rewrite Hy;
  [symmetry | ]; apply H; exact Hx.
Qed.

(* two continuous functions on trees that agree node by node are equal *)
Section TreeInd.

Variable D : DCPO.
Variable P : DCPO.
Variables f g : IT D -> P.
Hypothesis f_cont : is_continuous (P1 := IT D) (P2 := P) f.
Hypothesis g_cont : is_continuous (P1 := IT D) (P2 := P) g.
Hypothesis H_bot : f bot = g bot.
Hypothesis H_node : forall (l : Lab D) (k : CONT Pos (IT D)),
  (forall x, ok D l x -> f (fonc k x) = g (fonc k x)) ->
  f (NodeC D l k) = g (NodeC D l k).

Local Abbreviation TP := (IT D).
Local Abbreviation PS := (fstep A cL cB D TP (tretC A cL cB D) (tnodeC A cL cB D)).
Local Abbreviation ccst := (@Build_CONT Pos (IT D) (fun _ => bot)
  (cst_is_continuous (P1 := Pos) (P2 := IT D) bot)).

Theorem tree_eq_ind (t : IT D) : f t = g t.
Proof.
rewrite <- (copy_id A cL cB D t).
revert t.
apply (ffix_ind (X := CONT_CPO (TP) (TP)) PS
  (fun psi => forall t, f (fonc psi t) = g (fonc psi t))).
- apply continuous_implies_monotonic. apply fstep_continuous.
- apply (admissible_forall (X := CONT_DCPO (IT D) TP)
    (fun t psi => f (fonc psi t) = g (fonc psi t))).
  intro t.
  apply (admissible_eq_cont (CONT_DCPO (IT D) TP) P
    (fun psi : CONT (IT D) TP => f (fonc psi t))
    (fun psi : CONT (IT D) TP => g (fonc psi t))).
  + exact (comp_is_continuous (P1 := CONT_DCPO (IT D) TP) (P2 := IT D)
      (P3 := P) f (fun psi : CONT (IT D) TP => fonc psi t) f_cont
      (eval_at_continuous (IT D) TP t)).
  + exact (comp_is_continuous (P1 := CONT_DCPO (IT D) TP) (P2 := IT D)
      (P3 := P) g (fun psi : CONT (IT D) TP => fonc psi t) g_cont
      (eval_at_continuous (IT D) TP t)).
- intro t. exact H_bot.
- intros psi IH t.
  destruct (tree_cases A cL cB D t) as [-> | [(x & ->) | (a & u & k & ->)]].
  + rewrite ps_bot. exact H_bot.
  + rewrite ps_ret.
    change (f (NodeC D (sg (option A) (LabF D) None x) ccst) =
      g (NodeC D (sg (option A) (LabF D) None x) ccst)).
    apply H_node. intros y Hok. discriminate Hok.
  + rewrite ps_node.
    match goal with |- context [tnode _ _ _ _ a u ?c0] =>
      assert (E : tnode A cL cB D a u c0 =
        NodeC D (sg (option A) (LabF D) (Some a) u) (sgextC (IT D) a c0));
      [ | rewrite E; apply H_node; intros (a' & b) Hok ] end.
    * unfold NodeC, Node, sg. cbv beta iota. f_equal.
      apply CONT_equal. extensionality b. symmetry.
      exact (sgext_at A (fun a => B a) (IT D) a _ b).
    * unfold ok in Hok. cbn in Hok. injection Hok as <-.
      unfold sgextC, sgext. cbn [fonc projT1 projT2].
      destruct (oracle (a = a)) as [e | ne]; [ | now elim ne].
      rewrite (proof_irrelevance _ e eq_refl). exact (IH (fonc k b)).
Qed.

End TreeInd.

(* an admissible property, read through a continuous function *)
Lemma admissible_comp (X Y : DCPO) (Q : Y -> Prop) (h : X -> Y) :
admissible (X := Y) Q -> is_continuous (P1 := X) (P2 := Y) h ->
admissible (X := X) (fun x => Q (h x)).
Proof.
intros HQ Hh S Hd H. cbv beta.
destruct (Hh S Hd) as (Hd' & E). rewrite E.
apply HQ. intros y (x & Hx & ->). exact (H x Hx).
Qed.

(* an admissible property that holds node by node holds for all trees *)
Section TreeAdmInd.

Variable D : DCPO.
Variable Q : IT D -> Prop.
Hypothesis Q_adm : admissible (X := IT D) Q.
Hypothesis Q_bot : Q bot.
Hypothesis Q_node : forall (l : Lab D) (k : CONT Pos (IT D)),
  (forall x, ok D l x -> Q (fonc k x)) -> Q (NodeC D l k).

Local Abbreviation TP := (IT D).
Local Abbreviation PS := (fstep A cL cB D TP (tretC A cL cB D) (tnodeC A cL cB D)).
Local Abbreviation ccst := (@Build_CONT Pos (IT D) (fun _ => bot)
  (cst_is_continuous (P1 := Pos) (P2 := IT D) bot)).

Theorem tree_adm_ind (t : IT D) : Q t.
Proof.
rewrite <- (copy_id A cL cB D t).
revert t.
apply (ffix_ind (X := CONT_CPO (TP) (TP)) PS
  (fun psi => forall t, Q (fonc psi t))).
- apply continuous_implies_monotonic. apply fstep_continuous.
- apply (admissible_forall (X := CONT_DCPO (IT D) TP)
    (fun t psi => Q (fonc psi t))).
  intro t.
  exact (admissible_comp (CONT_DCPO (IT D) TP) (IT D) Q
    (fun psi : CONT (IT D) TP => fonc psi t) Q_adm
    (eval_at_continuous (IT D) TP t)).
- intro t. exact Q_bot.
- intros psi IH t.
  destruct (tree_cases A cL cB D t) as [-> | [(x & ->) | (a & u & k & ->)]].
  + rewrite ps_bot. exact Q_bot.
  + rewrite ps_ret.
    change (Q (NodeC D (sg (option A) (LabF D) None x) ccst)).
    apply Q_node. intros y Hok. discriminate Hok.
  + rewrite ps_node.
    match goal with |- context [tnode _ _ _ _ a u ?c0] =>
      assert (E : tnode A cL cB D a u c0 =
        NodeC D (sg (option A) (LabF D) (Some a) u) (sgextC (IT D) a c0));
      [ | rewrite E; apply Q_node; intros (a' & b) Hok ] end.
    * unfold NodeC, Node, sg. cbv beta iota. f_equal.
      apply CONT_equal. extensionality b. symmetry.
      exact (sgext_at A (fun a => B a) (IT D) a _ b).
    * unfold ok in Hok. cbn in Hok. injection Hok as <-.
      unfold sgextC, sgext. cbn [fonc projT1 projT2].
      destruct (oracle (a = a)) as [e | ne]; [ | now elim ne].
      rewrite (proof_irrelevance _ e eq_refl). exact (IH (fonc k b)).
Qed.

End TreeAdmInd.

(* trees related by a bisimulation are equal *)
Section Bisim.

Variable D : DCPO.

Lemma Root_tbot : Root D (tbot A cL cB D) = lbot.
Proof.
exact (Root_bot D).
Qed.

Lemma Root_tret (x : D) :
Root D (tret A cL cB D x) = lift (sg (option A) (LabF D) None x).
Proof.
unfold Root. rewrite tunfold_ret. reflexivity.
Qed.

Lemma Root_tnode (a : A) (u : L a) (k : CONT (B a) (IT D)) :
Root D (tnode A cL cB D a u k) = lift (sg (option A) (LabF D) (Some a) u).
Proof.
unfold Root. rewrite tunfold_node. reflexivity.
Qed.

Lemma Kid_tnode (a : A) (u : L a) (k : CONT (B a) (IT D)) (b : B a) :
Kid D (tnode A cL cB D a u k) (sg A (fun a => B a) a b) = fonc k b.
Proof.
unfold Kid. rewrite tunfold_node.
cbn [sext kid_case scase sinr projT1 projT2 snd].
exact (sgext_at A (fun a => B a) (IT D) a _ b).
Qed.

Lemma lift_lab_inj (l l' : Lab D) : lift l = lift l' -> l = l'.
Proof.
intro H.
exact (f_equal (fun o => match o with lift m => m | lbot => l end) H).
Qed.

Definition is_bisim (R : IT D -> IT D -> Prop) : Prop :=
forall t t', R t t' ->
  Root D t = Root D t' /\
  forall l x, Root D t = lift l -> ok D l x -> R (Kid D t x) (Kid D t' x).

Theorem bisim_eq (R : IT D -> IT D -> Prop) :
is_bisim R -> forall t t', R t t' -> t = t'.
Proof.
intro HR. apply (tree_bisim_eq A cL cB D R).
intros t t' Ht. destruct (HR t t' Ht) as (Er & Ek).
destruct (tree_cases A cL cB D t) as [-> | [(x & ->) | (a & u & k & ->)]].
- left. split; [reflexivity | ].
  apply no_root_bot. rewrite <- Er. exact (Root_bot D).
- right. left. exists x. split; [reflexivity | ].
  rewrite Root_tret in Er.
  destruct (tree_cases A cL cB D t') as [-> | [(x' & ->) | (a' & u' & k' & ->)]].
  + rewrite Root_tbot in Er. discriminate Er.
  + rewrite Root_tret in Er. apply lift_lab_inj in Er.
    apply inj_pair2 in Er. now subst x'.
  + rewrite Root_tnode in Er. apply lift_lab_inj in Er.
    discriminate (f_equal (@projT1 _ _) Er).
- right. right.
  rewrite Root_tnode in Er.
  destruct (tree_cases A cL cB D t') as [-> | [(x' & ->) | (a' & u' & k' & ->)]].
  + rewrite Root_tbot in Er. discriminate Er.
  + rewrite Root_tret in Er. apply lift_lab_inj in Er.
    discriminate (f_equal (@projT1 _ _) Er).
  + rewrite Root_tnode in Er. apply lift_lab_inj in Er.
    assert (Ea := f_equal (@projT1 _ _) Er). cbn in Ea.
    injection Ea as <-. apply inj_pair2 in Er. subst u'.
    exists a, u, k, k'. split; [reflexivity | split; [reflexivity | ]].
    intro b. rewrite <- (Kid_tnode a u k b), <- (Kid_tnode a u k' b).
    apply Ek with (l := sg (option A) (LabF D) (Some a) u).
    * apply Root_tnode.
    * reflexivity.
Qed.

End Bisim.

(* fold: a function on the labels, given the results for the subtrees *)
Section Fold.

Variable D : DCPO.
Variable Y : CPO.
Local Abbreviation KY := (CONT Pos Y).
Local Abbreviation PH := (CONT (IT D) Y).

Variable g : Lab D -> KY -> Y.
Hypothesis g_cont_k : forall l,
  is_continuous (P1 := CONT_DCPO Pos Y) (P2 := Y) (g l).
Hypothesis g_cont_l : forall k : KY,
  is_continuous (P1 := Lab D) (P2 := Y) (fun l => g l k).
Hypothesis g_ext : forall l (k k' : KY),
  (forall x, ok D l x -> fonc k x = fonc k' x) -> g l k = g l k'.

(* the results for the subtrees of t *)
Definition kids (phi : PH) (t : IT D) : KY :=
@Build_CONT Pos Y (fun x => fonc phi (Kid D t x))
  (comp_is_continuous (P1 := Pos) (P2 := IT D) (P3 := Y)
     (fonc phi) (Kid D t) (cont phi) (Kid_continuous D t)).

Lemma kids_continuous_tree (phi : PH) :
is_continuous (P1 := IT D) (P2 := CONT_DCPO Pos Y) (kids phi).
Proof.
apply fonc_enough_for_cont.
apply (exp_is_continuous (P := IT D) (A := Pos) (B := Y)).
intro x.
exact (comp_is_continuous (P1 := IT D) (P2 := IT D) (P3 := Y)
  (fonc phi) (fun t => Kid D t x) (cont phi) (Kid_continuous_tree D x)).
Qed.

Lemma kids_continuous_fun (t : IT D) :
is_continuous (P1 := CONT_DCPO (IT D) Y) (P2 := CONT_DCPO Pos Y)
  (fun phi => kids phi t).
Proof.
apply fonc_enough_for_cont.
apply (exp_is_continuous (P := CONT_DCPO (IT D) Y) (A := Pos) (B := Y)).
intro x. exact (eval_at_continuous (IT D) Y (Kid D t x)).
Qed.

(* apply g if there is a label *)
Definition gs (c : LIFT (Lab D) * KY) : Y :=
match fst c with lift l => g l (snd c) | lbot => bot end.

Lemma gs_continuous :
is_continuous (P1 := PROD_DCPO (LIFT_DCPO (Lab D)) (CONT_DCPO Pos Y))
  (P2 := Y) gs.
Proof.
apply (argwise_continuous (A := LIFT_DCPO (Lab D)) (B := CONT_DCPO Pos Y)
  (C := Y)).
- intros [l|]; unfold gs; cbn [fst snd].
  + apply g_cont_k.
  + apply (cst_is_continuous (P1 := CONT_DCPO Pos Y) (P2 := Y)).
- intro k.
  exact (sext_continuous (Lab D) Y (fun l => g l k) (g_cont_l k)).
Qed.

Definition step_fun (phi : PH) (t : IT D) : Y := gs (Root D t, kids phi t).

Lemma step_fun_continuous (phi : PH) :
is_continuous (P1 := IT D) (P2 := Y) (step_fun phi).
Proof.
apply (comp_is_continuous
  (P1 := IT D) (P2 := PROD_DCPO (LIFT_DCPO (Lab D)) (CONT_DCPO Pos Y))
  (P3 := Y) gs (fun t => (Root D t, kids phi t))).
- exact gs_continuous.
- apply (pairing_is_continuous (IT D) (LIFT_DCPO (Lab D)) (CONT_DCPO Pos Y)).
  + apply Root_continuous.
  + apply kids_continuous_tree.
Qed.

Definition fold_step (phi : PH) : PH :=
@Build_CONT (IT D) Y (step_fun phi) (step_fun_continuous phi).

Lemma fold_step_continuous :
is_continuous (P1 := CONT_CPO (IT D) Y) (P2 := CONT_CPO (IT D) Y) fold_step.
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO (IT D) Y) (B := IT D) (C := Y)).
apply (exp_is_continuous (P := CONT_DCPO (IT D) Y) (A := IT D) (B := Y)).
intro t. unfold comp. cbn [fold_step fonc]. unfold step_fun, gs.
cbn [fst snd]. destruct (Root D t) as [l|].
- exact (comp_is_continuous (P1 := CONT_DCPO (IT D) Y)
    (P2 := CONT_DCPO Pos Y) (P3 := Y) (g l) (fun phi => kids phi t)
    (g_cont_k l) (kids_continuous_fun t)).
- apply (cst_is_continuous (P1 := CONT_DCPO (IT D) Y) (P2 := Y)).
Qed.

(* the fold, a continuous function of the tree *)
Definition fold : PH := ffix (X := CONT_CPO (IT D) Y) fold_step.

Lemma fold_unfold : fold = fold_step fold.
Proof.
symmetry.
exact (ffix_fixpoint_eq (X := CONT_CPO (IT D) Y) fold_step fold_step_continuous).
Qed.

Lemma fold_eq (t : IT D) : fonc fold t = step_fun fold t.
Proof.
exact (f_equal (fun phi : PH => fonc phi t) fold_unfold).
Qed.

(* a tree without a root gives the least result *)
Lemma fold_no_root (t : IT D) : Root D t = lbot -> fonc fold t = bot.
Proof.
intro H. rewrite fold_eq. unfold step_fun, gs. cbn [fst snd].
now rewrite H.
Qed.

(* at a tree with a root, the fold combines the folds of the subtrees *)
Lemma fold_root (t : IT D) (l : Lab D) :
Root D t = lift l -> fonc fold t = g l (kids fold t).
Proof.
intro H. rewrite fold_eq. unfold step_fun, gs. cbn [fst snd].
now rewrite H.
Qed.

(* at a node, the fold combines the folds of the subtrees *)
Theorem fold_Node (l : Lab D) (K : Pos -> IT D) HK (k : KY) :
(forall x, ok D l x -> fonc k x = fonc fold (K x)) ->
fonc fold (Node D l K HK) = g l k.
Proof.
intro Hk. rewrite fold_eq. unfold step_fun, gs. cbn [fst snd].
rewrite (Root_Node D l K HK).
apply g_ext. intros x Hok. rewrite (Hk x Hok).
change (fonc fold (Kid D (Node D l K HK) x) = fonc fold (K x)).
now rewrite (Kid_Node D l K HK x Hok).
Qed.

(* the fold is the least function with these two properties *)
Theorem fold_least (theta : PH) :
(forall t, step_fun theta t <= fonc theta t) ->
forall t, fonc fold t <= fonc theta t.
Proof.
intros H t.
assert (Hl := StrongKleene (A := CONT_CPO (IT D) Y) fold_step
  fold_step_continuous).
exact (proj2 Hl theta H t).
Qed.

End Fold.

(* a strict continuous function that computes as the fold is the fold *)
Section FoldUnique.

Variable D : DCPO.
Variable Y : CPO.
Variable g : Lab D -> CONT Pos Y -> Y.
Hypothesis g_cont_k : forall l,
  is_continuous (P1 := CONT_DCPO Pos Y) (P2 := Y) (g l).
Hypothesis g_cont_l : forall k : CONT Pos Y,
  is_continuous (P1 := Lab D) (P2 := Y) (fun l => g l k).
Hypothesis g_ext : forall l (k k' : CONT Pos Y),
  (forall x, ok D l x -> fonc k x = fonc k' x) -> g l k = g l k'.

Local Abbreviation fd := (fold D Y g g_cont_k g_cont_l).

Variable theta : CONT (IT D) Y.
Hypothesis theta_strict : fonc theta bot = bot.
Hypothesis theta_root : forall t l,
  Root D t = lift l -> fonc theta t = g l (kids D Y theta t).

Lemma theta_NodeC (l : Lab D) (k : CONT Pos (IT D)) :
fonc theta (NodeC D l k) = g l (ccomp theta k).
Proof.
rewrite (theta_root (NodeC D l k) l (Root_NodeC D l k)).
apply g_ext. intros x Hok.
change (fonc theta (Kid D (NodeC D l k) x) = fonc theta (fonc k x)).
f_equal. exact (Kid_Node D l _ _ x Hok).
Qed.

Theorem fold_unique (t : IT D) : fonc theta t = fonc fd t.
Proof.
apply (tree_eq_ind D Y (fonc theta) (fonc fd) (cont theta) (cont fd)).
- rewrite theta_strict. symmetry.
  exact (fold_no_root D Y g g_cont_k g_cont_l _ (Root_bot D)).
- intros l k Hk. rewrite theta_NodeC. symmetry.
  etransitivity;
    [exact (fold_Node D Y g g_cont_k g_cont_l g_ext l (fonc k) (cont k)
      (ccomp fd k) (fun x _ => eq_refl)) | ].
  apply g_ext. intros x Hok. symmetry. exact (Hk x Hok).
Qed.

End FoldUnique.

(* a strict continuous function after a fold is a fold *)
Section FoldFusion.

Variable D : DCPO.
Variable Y : CPO.
Variable g : Lab D -> CONT Pos Y -> Y.
Hypothesis g_cont_k : forall l,
  is_continuous (P1 := CONT_DCPO Pos Y) (P2 := Y) (g l).
Hypothesis g_cont_l : forall k : CONT Pos Y,
  is_continuous (P1 := Lab D) (P2 := Y) (fun l => g l k).

Variable Z : CPO.
Variable g' : Lab D -> CONT Pos Z -> Z.
Hypothesis g'_cont_k : forall l,
  is_continuous (P1 := CONT_DCPO Pos Z) (P2 := Z) (g' l).
Hypothesis g'_cont_l : forall k : CONT Pos Z,
  is_continuous (P1 := Lab D) (P2 := Z) (fun l => g' l k).
Hypothesis g'_ext : forall l (k k' : CONT Pos Z),
  (forall x, ok D l x -> fonc k x = fonc k' x) -> g' l k = g' l k'.

Local Abbreviation fd := (fold D Y g g_cont_k g_cont_l).
Local Abbreviation fd' := (fold D Z g' g'_cont_k g'_cont_l).

Variable h : CONT Y Z.
Hypothesis h_strict : fonc h bot = bot.
Hypothesis h_node : forall l k, fonc h (g l k) = g' l (ccomp h k).

Theorem fold_fusion (t : IT D) : fonc h (fonc fd t) = fonc fd' t.
Proof.
apply (fold_unique D Z g' g'_cont_k g'_cont_l g'_ext (ccomp h fd)).
- change (fonc h (fonc fd bot) = bot).
  rewrite (fold_no_root D Y g g_cont_k g_cont_l _ (Root_bot D)).
  exact h_strict.
- intros t0 l Hl. change (fonc h (fonc fd t0) = g' l
    (kids D Z (ccomp h fd) t0)).
  rewrite (fold_root D Y g g_cont_k g_cont_l t0 l Hl).
  rewrite h_node. f_equal. now apply CONT_equal.
Qed.

End FoldFusion.

Definition lret (D : DCPO) (d : D) : Lab D := sg (option A) (LabF D) None d.
Definition lop (D : DCPO) (a : A) (u : L a) : Lab D :=
sg (option A) (LabF D) (Some a) u.

Local Abbreviation NC := (fun D : DCPO =>
  NodeC D).

Definition no_kids (D : DCPO) : CONT Pos (IT D) :=
@Build_CONT Pos (IT D) (fun _ => bot)
  (cst_is_continuous (P1 := Pos) (P2 := IT D) bot).

(* the tree that returns d *)
Definition ret_tree (D : DCPO) (d : D) : IT D := NC D (lret D d) (no_kids D).

(* the tree that performs a on u and continues with k *)
Definition vis (D : DCPO) (a : A) (u : L a) (k : CONT Pos (IT D)) : IT D :=
NC D (lop D a u) k.

Lemma ret_tree_continuous (D : DCPO) :
is_continuous (P1 := D) (P2 := IT D) (ret_tree D).
Proof.
exact (comp_is_continuous (P1 := D) (P2 := Lab D) (P3 := IT D)
  (fun l => NC D l (no_kids D)) (sg (option A) (LabF D) None)
  (NodeC_cont_l D (no_kids D))
  (sg_continuous (option A) (LabF D) None)).
Qed.

Definition retC (D : DCPO) : CONT D (IT D) :=
@Build_CONT D (IT D) (ret_tree D) (ret_tree_continuous D).

(* a tree whose root is a return has no subtrees that count *)
Lemma ret_tree_any (D : DCPO) (d : D) (k : CONT Pos (IT D)) :
NC D (lret D d) k = ret_tree D d.
Proof.
apply NodeC_ext. intros x Hok. discriminate Hok.
Qed.

(* performing a on u and returning the response *)
Definition trigger (a : A) (u : L a) : IT (B a) :=
vis (B a) a u (sgextC (IT (B a)) a (retC (B a))).

Section Bind.

Variable D E : DCPO.
Variable f : CONT D (IT E).

Definition gb (l : Lab D) (k : CONT Pos (IT E)) : IT E :=
match l with
| existT _ o v =>
    match o return LabF D o -> IT E with
    | None => fun d => f d
    | Some a => fun u => vis E a u k
    end v
end.

Lemma gb_cont_k (l : Lab D) :
is_continuous (P1 := CONT_DCPO Pos (IT E)) (P2 := IT E) (gb l).
Proof.
destruct l as ([a|] & v); cbn [gb].
- apply (NodeC_cont_k E).
- apply (cst_is_continuous (P1 := CONT_DCPO Pos (IT E)) (P2 := IT E)).
Qed.

Lemma gb_cont_l (k : CONT Pos (IT E)) :
is_continuous (P1 := Lab D) (P2 := IT E) (fun l => gb l k).
Proof.
apply (sg_case_continuous (option A) (LabF D) (IT E)).
intros [a|]; unfold sg; cbn [gb].
- exact (comp_is_continuous (P1 := L a) (P2 := Lab E) (P3 := IT E)
    (fun l => NC E l k) (sg (option A) (LabF E) (Some a))
    (NodeC_cont_l E k)
    (sg_continuous (option A) (LabF E) (Some a))).
- exact (cont f).
Qed.

Lemma gb_ext (l : Lab D) (k k' : CONT Pos (IT E)) :
(forall x, ok D l x -> k x = k' x) -> gb l k = gb l k'.
Proof.
destruct l as ([a|] & v); cbn [gb]; intro H; [|reflexivity].
apply NodeC_ext. intros x Hok. apply H. exact Hok.
Qed.

(* sequencing: replace each return of the tree by the tree f gives *)
Definition bindC : CONT (IT D) (IT E) :=
fold D (IT E) gb gb_cont_k gb_cont_l.

Lemma bind_strict : bindC bot = bot.
Proof.
exact (fold_no_root D (IT E)
  gb gb_cont_k gb_cont_l _
  (Root_bot D)).
Qed.

Lemma bind_ret_l (d : D) : bindC (ret_tree D d) = f d.
Proof.
exact (fold_root D (IT E)
  gb gb_cont_k gb_cont_l (ret_tree D d) (lret D d)
  (Root_NodeC D _ _)).
Qed.

Lemma bind_vis (a : A) (u : L a) (k : CONT Pos (IT D)) :
bindC (vis D a u k) = vis E a u (ccomp bindC k).
Proof.
etransitivity.
{ exact (fold_root D (IT E)
    gb gb_cont_k gb_cont_l (vis D a u k) (lop D a u)
    (Root_NodeC D _ _)). }
apply (NodeC_ext E (lop E a u)).
intros x Hok.
change (bindC (Kid D
  (vis D a u k) x) = bindC (k x)).
f_equal.
exact (Kid_Node D (lop D a u)
  (fonc k) (cont k) x Hok).
Qed.

End Bind.

Definition idC (X : DCPO) : CONT X X :=
@Build_CONT X X (fun x => x) (id_is_continuous (P := X)).

(* sequencing with return does nothing *)
Theorem bind_ret_r (D : DCPO) (t : IT D) : bindC D D (retC D) t = t.
Proof.
symmetry.
apply (fold_unique D (IT D)
  (gb D D (retC D)) (gb_cont_k D D (retC D)) (gb_cont_l D D (retC D))
  (gb_ext D D (retC D)) (idC (IT D))); [reflexivity|].
intros t0 l Hl.
etransitivity.
{ exact (root_Node D t0 l Hl). }
destruct l as ([a|] & v).
- apply (NodeC_ext D
    (lop D a v)
    (@Build_CONT Pos (IT D) _
       (Kid_continuous D t0))).
  intros x _. reflexivity.
- exact (ret_tree_any D v
    (@Build_CONT Pos (IT D) _
       (Kid_continuous D t0))).
Qed.

(* sequencing is associative *)
Theorem bind_assoc (D E G : DCPO) (f : CONT D (IT E)) (h : CONT E (IT G))
(t : IT D) :
bindC E G h (bindC D E f t) = bindC D G (ccomp (bindC E G h) f) t.
Proof.
apply (fold_fusion D
  (IT E) (gb D E f) (gb_cont_k D E f) (gb_cont_l D E f)
  (IT G) (gb D G (ccomp (bindC E G h) f))
  (gb_cont_k D G (ccomp (bindC E G h) f))
  (gb_cont_l D G (ccomp (bindC E G h) f))
  (gb_ext D G (ccomp (bindC E G h) f))
  (bindC E G h) (bind_strict E G h)).
intros l k. destruct l as ([a|] & v); cbn [gb].
- apply bind_vis.
- reflexivity.
Qed.

(* an operation node is its trigger followed by its continuation *)
Theorem vis_trigger (D : DCPO) (a : A) (u : L a) (k : CONT Pos (IT D)) :
vis D a u k = bindC (B a) D (ccomp k (sgC a)) (trigger a u).
Proof.
unfold trigger. rewrite bind_vis.
apply (NodeC_ext D (lop D a u)).
intros (a' & b) Hok. injection Hok as Hok. subst a'.
change (k (sg A (fun a => B a) a b) =
  bindC (B a) D (ccomp k (sgC a))
    (sgext A (fun a => B a) (IT (B a)) a (ret_tree (B a))
       (sg A (fun a => B a) a b))).
rewrite sgext_at. now rewrite bind_ret_l.
Qed.

Section BindCont.

Variable D E : DCPO.

Local Abbreviation X := (CONT_CPO (IT D) (IT E)).
Local Abbreviation FS := (fun f : CONT D (IT E) =>
  fold_step D (IT E)
    (gb D E f) (gb_cont_k D E f) (gb_cont_l D E f)).

(* one unfolding of bind, as a continuous function *)
Definition bstep (f : CONT D (IT E)) : CONT X X :=
@Build_CONT X X (FS f)
  (fold_step_continuous D (IT E)
     (gb D E f) (gb_cont_k D E f) (gb_cont_l D E f)).

Lemma bstep_continuous :
is_continuous (P1 := CONT_DCPO D (IT E)) (P2 := CONT_DCPO X X) bstep.
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO D (IT E)) (B := X) (C := X)).
apply (exp_is_continuous (P := CONT_DCPO D (IT E)) (A := CONT (IT D) (IT E))
  (B := X)).
intro phi.
apply (fonc_enough_for_cont (A := CONT_DCPO D (IT E)) (B := IT D)
  (C := IT E) (fun f => FS f phi)).
apply (exp_is_continuous (P := CONT_DCPO D (IT E)) (A := IT D) (B := IT E)).
intro t. unfold comp. cbn [fold_step fonc]. unfold step_fun, gs.
cbn [fst snd].
destruct (Root D t)
  as [([a|] & v)|]; cbn [gb].
- apply (cst_is_continuous (P1 := CONT_DCPO D (IT E)) (P2 := IT E)).
- exact (eval_at_continuous D (IT E) v).
- apply (cst_is_continuous (P1 := CONT_DCPO D (IT E)) (P2 := IT E)).
Qed.

(* sequencing is continuous in the function *)
Theorem bind_continuous_f (t : IT D) :
is_continuous (P1 := CONT_DCPO D (IT E)) (P2 := IT E)
  (fun f => bindC D E f t).
Proof.
exact (comp_is_continuous (P1 := CONT_DCPO D (IT E)) (P2 := X)
  (P3 := IT E) (fun phi : CONT (IT D) (IT E) => fonc phi t)
  (fun f => ffix (X := X) (fonc (bstep f)))
  (eval_at_continuous (IT D) (IT E) t)
  (comp_is_continuous (P1 := CONT_DCPO D (IT E)) (P2 := CONT_DCPO X X)
     (P3 := X) (fun F : CONT X X => ffix (fonc F)) bstep
     (ffix_is_continuous X) bstep_continuous)).
Qed.

End BindCont.

End ITree.

(* unfold the trees last, so that unification stays fast *)
Strategy opaque [IT].
