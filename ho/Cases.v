From Stdlib Require Import Classical FunctionalExtensionality
 ProofIrrelevance Eqdep.
From HO Require Export Compat.

Unset Implicit Arguments.

(* an operation followed by a continuation on its responses *)
Section Impure.

Variable F : SIG.
Variable D : DCPO.

Local Abbreviation PosF := (Pos (sA F) (sB F)).
Local Abbreviation LabD := (Lab (sA F) (sL F) D).
Local Abbreviation NCF := (NodeC (sA F) (sLf F) (sBf F) D).

Definition impureC (a : sA F) (u : sL F a)
(k : CONT (sB F a) (itree F D)) : itree F D :=
vis (sA F) (sLf F) (sBf F) D a u (sgextC (sA F) (sB F) (itree F D) a k).

Lemma sgextC_continuous (a : sA F) :
is_continuous (P1 := CONT_DCPO (sB F a) (itree F D))
  (P2 := CONT_DCPO PosF (itree F D))
  (sgextC (sA F) (sB F) (itree F D) a).
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO (sB F a) (itree F D))
  (B := PosF) (C := itree F D)).
apply (exp_is_continuous (P := CONT_DCPO (sB F a) (itree F D))
  (A := PosF) (B := itree F D)).
intro x. unfold comp. cbn [sgextC fonc]. unfold sgext.
destruct (oracle (a = projT1 x)) as [e | ne].
- exact (eval_at_continuous (sB F a) (itree F D) _).
- apply (cst_is_continuous (P1 := CONT_DCPO (sB F a) (itree F D))
    (P2 := itree F D)).
Qed.

Lemma impureC_continuous_k (a : sA F) (u : sL F a) :
is_continuous (P1 := CONT_DCPO (sB F a) (itree F D)) (P2 := itree F D)
  (impureC a u).
Proof.
exact (comp_is_continuous (P1 := CONT_DCPO (sB F a) (itree F D))
  (P2 := CONT_DCPO PosF (itree F D)) (P3 := itree F D)
  (NCF (lop (sA F) (sL F) D a u))
  (sgextC (sA F) (sB F) (itree F D) a)
  (NodeC_cont_k (sA F) (sLf F) (sBf F) D
     (lop (sA F) (sL F) D a u))
  (sgextC_continuous a)).
Qed.

Lemma impureC_continuous_u (a : sA F) (k : CONT (sB F a) (itree F D)) :
is_continuous (P1 := sL F a) (P2 := itree F D) (fun u => impureC a u k).
Proof.
exact (comp_is_continuous (P1 := sL F a) (P2 := LabD) (P3 := itree F D)
  (fun l => NCF l (sgextC (sA F) (sB F) (itree F D) a k))
  (sg (option (sA F)) (LabF (sA F) (sL F) D) (Some a))
  (NodeC_cont_l (sA F) (sLf F) (sBf F) D
     (sgextC (sA F) (sB F) (itree F D) a k))
  (sg_continuous (option (sA F)) (LabF (sA F) (sL F) D) (Some a))).
Qed.

(* the subtree of such a node at a response *)
Lemma Kid_impureC (a : sA F) (u : sL F a) (k : CONT (sB F a) (itree F D))
(b : sB F a) :
Kid (sA F) (sLf F) (sBf F) D (impureC a u k)
  (sg (sA F) (fun a => sB F a) a b) = fonc k b.
Proof.
etransitivity.
- exact (Kid_Node (sA F) (sLf F) (sBf F) D
    (lop (sA F) (sL F) D a u) _ _
    (sg (sA F) (fun a => sB F a) a b) eq_refl).
- exact (sgext_at (sA F) (fun a => sB F a) (itree F D) a (fonc k) b).
Qed.

End Impure.

(* bind goes under an operation node *)
Lemma fbind_impureC (F : SIG) (D D' : DCPO) (a : sA F) (u : sL F a)
(k : CONT (sB F a) (itree F D)) (f : CONT D (itree F D')) :
fbind (impureC F D a u k) f =
impureC F D' a u (ccomp (bindC (sA F) (sLf F) (sBf F) D D' f) k).
Proof.
unfold fbind, impureC. etransitivity; [apply bind_vis|].
apply (NodeC_ext (sA F) (sLf F) (sBf F) D' (lop (sA F) (sL F) D' a u)).
intros (a' & b) Hok. injection Hok as Hok. subst a'.
change (cont_fun (bindC (sA F) (sLf F) (sBf F) D D' f)
  (sgext (sA F) (fun a => sB F a) (itree F D) a (fonc k)
     (sg (sA F) (fun a => sB F a) a b)) =
  sgext (sA F) (fun a => sB F a) (itree F D') a
    (fonc (ccomp (bindC (sA F) (sLf F) (sBf F) D D' f) k))
    (sg (sA F) (fun a => sB F a) a b)).
now rewrite !sgext_at.
Qed.

(* an operation node is its trigger followed by its continuation *)
Lemma impureC_fbind (F : SIG) (D : DCPO) (a : sA F) (u : sL F a)
(k : CONT (sB F a) (itree F D)) :
impureC F D a u k = fbind (trig F a u) k.
Proof.
unfold impureC, fbind, trig. rewrite vis_trigger.
apply (f_equal (fun c => cont_fun
  (bindC (sA F) (sLf F) (sBf F) (sB F a) D c)
  (trigger (sA F) (sLf F) (sBf F) a u))).
apply CONT_equal. extensionality b.
exact (sgext_at (sA F) (fun a => sB F a) (itree F D) a (fonc k) b).
Qed.

(* case analysis on the trees over a signature *)
Section Cases.

Variable F : SIG.
Variable D : DCPO.

Local Abbreviation PosF := (Pos (sA F) (sB F)).
Local Abbreviation LabD := (Lab (sA F) (sL F) D).
Local Abbreviation RT := (Root (sA F) (sLf F) (sBf F) D).
Local Abbreviation KD := (Kid (sA F) (sLf F) (sBf F) D).
Local Abbreviation NCF := (NodeC (sA F) (sLf F) (sBf F) D).
Local Abbreviation lretD := (lret (sA F) (sL F) D).
Local Abbreviation lopD := (lop (sA F) (sL F) D).

(* the root of each kind of tree *)
Lemma Root_fbot : RT (fbot F D) = lbot.
Proof.
exact (Root_bot (sA F) (sLf F) (sBf F) D).
Qed.

Lemma Root_pure (x : D) : RT (pure F D x) = lift (lretD x).
Proof.
exact (Root_NodeC (sA F) (sLf F) (sBf F) D _ _).
Qed.

Lemma Root_impureC (a : sA F) (u : sL F a)
(k : CONT (sB F a) (itree F D)) :
RT (impureC F D a u k) = lift (lopD a u).
Proof.
exact (Root_NodeC (sA F) (sLf F) (sBf F) D _ _).
Qed.

Lemma lift_inj (l l' : LabD) : lift l = lift l' -> l = l'.
Proof.
intro H.
exact (f_equal (fun o => match o with lift m => m | lbot => l end) H).
Qed.

(* the three kinds of trees are distinct *)
Lemma pure_not_fbot (x : D) : pure F D x <> fbot F D.
Proof.
intro H. apply (f_equal RT) in H.
rewrite Root_pure, Root_fbot in H. discriminate H.
Qed.

Lemma impureC_not_fbot (a : sA F) (u : sL F a)
(k : CONT (sB F a) (itree F D)) :
impureC F D a u k <> fbot F D.
Proof.
intro H. apply (f_equal RT) in H.
rewrite Root_impureC, Root_fbot in H. discriminate H.
Qed.

Lemma pure_not_impureC (x : D) (a : sA F) (u : sL F a)
(k : CONT (sB F a) (itree F D)) :
pure F D x <> impureC F D a u k.
Proof.
intro H. apply (f_equal RT) in H.
rewrite Root_pure, Root_impureC in H.
apply lift_inj in H. apply (f_equal (@projT1 _ _)) in H.
discriminate H.
Qed.

(* a return determines its value *)
Lemma pure_injective (x x' : D) : pure F D x = pure F D x' -> x = x'.
Proof.
intro H. apply (f_equal RT) in H.
rewrite !Root_pure in H. apply lift_inj in H.
exact (inj_pair2 _ _ _ _ _ H).
Qed.

(* an operation node determines its operation *)
Lemma impureC_name (a a' : sA F) (u : sL F a) (u' : sL F a')
(k : CONT (sB F a) (itree F D)) (k' : CONT (sB F a') (itree F D)) :
impureC F D a u k = impureC F D a' u' k' -> a = a'.
Proof.
intro H. apply (f_equal RT) in H.
rewrite !Root_impureC in H. apply lift_inj in H.
apply (f_equal (@projT1 _ _)) in H.
injection H as H. exact H.
Qed.

(* and its argument and its continuation *)
Lemma impureC_injective (a : sA F) (u u' : sL F a)
(k k' : CONT (sB F a) (itree F D)) :
impureC F D a u k = impureC F D a u' k' -> u = u' /\ k = k'.
Proof.
intro H. split.
- apply (f_equal RT) in H.
  rewrite !Root_impureC in H. apply lift_inj in H.
  exact (inj_pair2 _ _ _ _ _ H).
- apply CONT_equal. extensionality b.
  rewrite <- (Kid_impureC F D a u k b), <- (Kid_impureC F D a u' k' b).
  now rewrite H.
Qed.

(* the subtrees of t at the responses of a *)
Definition kidC (t : itree F D) (a : sA F) : CONT (sB F a) (itree F D) :=
@Build_CONT (sB F a) (itree F D)
  (fun b => KD t (sg (sA F) (fun a => sB F a) a b))
  (comp_is_continuous (P1 := sB F a) (P2 := PosF) (P3 := itree F D)
     (KD t) (sg (sA F) (fun a => sB F a) a)
     (Kid_continuous (sA F) (sLf F) (sBf F) D t)
     (sg_continuous (sA F) (fun a => sB F a) a)).

(* a tree is undefined, a return or an operation node *)
Theorem itree_cases (t : itree F D) :
t = fbot F D \/
(exists x, t = pure F D x) \/
(exists a u k, t = impureC F D a u k).
Proof.
destruct (RT t) as [l|] eqn:Hr.
- right.
  assert (Ht := root_Node (sA F) (sLf F) (sBf F) D t l Hr).
  destruct l as ([a|] & v).
  + right. exists a, v, (kidC t a).
    etransitivity; [exact Ht|].
    apply (NodeC_ext (sA F) (sLf F) (sBf F) D (lopD a v)
      (@Build_CONT PosF (itree F D) (KD t)
         (Kid_continuous (sA F) (sLf F) (sBf F) D t))
      (sgextC (sA F) (sB F) (itree F D) a (kidC t a))).
    intros (a' & b) Hok. injection Hok as Hok. subst a'.
    symmetry.
    exact (sgext_at (sA F) (fun a => sB F a) (itree F D) a
      (fonc (kidC t a)) b).
  + left. exists v.
    etransitivity; [exact Ht|].
    exact (ret_tree_any (sA F) (sLf F) (sBf F) D v
      (@Build_CONT PosF (itree F D) (KD t)
         (Kid_continuous (sA F) (sLf F) (sBf F) D t))).
- left.
  exact (no_root_bot (sA F) (sLf F) (sBf F) D t Hr).
Qed.

(* an operation node, from its label and all its subtrees *)
Lemma NodeC_lop (a : sA F) (u : sL F a) (k : CONT PosF (itree F D)) :
NCF (lopD a u) k =
impureC F D a u (ccomp k (sgC (sA F) (sB F) a)).
Proof.
apply (NodeC_ext (sA F) (sLf F) (sBf F) D (lopD a u) k
  (sgextC (sA F) (sB F) (itree F D) a
     (ccomp k (sgC (sA F) (sB F) a)))).
intros (a' & b) Hok. injection Hok as Hok. subst a'.
symmetry.
exact (sgext_at (sA F) (fun a => sB F a) (itree F D) a
  (fonc (ccomp k (sgC (sA F) (sB F) a))) b).
Qed.

(* two continuous functions that agree case by case are equal *)
Theorem itree_eq_ind (P : DCPO) (f g : itree F D -> P) :
is_continuous (P1 := itree F D) (P2 := P) f ->
is_continuous (P1 := itree F D) (P2 := P) g ->
f (fbot F D) = g (fbot F D) ->
(forall x, f (pure F D x) = g (pure F D x)) ->
(forall (a : sA F) (u : sL F a) (k : CONT (sB F a) (itree F D)),
 (forall y, f (fonc k y) = g (fonc k y)) ->
 f (impureC F D a u k) = g (impureC F D a u k)) ->
forall t, f t = g t.
Proof.
intros Hf Hg Hbot Hpure Himp.
apply (tree_eq_ind (sA F) (sLf F) (sBf F) D P f g Hf Hg Hbot).
intros ([a|] & v) k Hk.
- change (f (NCF (lopD a v) k) = g (NCF (lopD a v) k)).
  rewrite (NodeC_lop a v k).
  apply Himp. intro y.
  exact (Hk (sg (sA F) (fun a => sB F a) a y) eq_refl).
- change (f (NCF (lretD v) k) = g (NCF (lretD v) k)).
  rewrite (ret_tree_any (sA F) (sLf F) (sBf F) D v k).
  exact (Hpure v).
Qed.

(* an admissible property that holds case by case holds for all trees *)
Theorem itree_adm_ind (Q : itree F D -> Prop) :
admissible (X := itree F D) Q ->
Q (fbot F D) ->
(forall x, Q (pure F D x)) ->
(forall (a : sA F) (u : sL F a) (k : CONT (sB F a) (itree F D)),
 (forall y, Q (fonc k y)) -> Q (impureC F D a u k)) ->
forall t, Q t.
Proof.
intros Hadm Hbot Hpure Himp.
apply (tree_adm_ind (sA F) (sLf F) (sBf F) D Q Hadm Hbot).
intros ([a|] & v) k Hk.
- change (Q (NCF (lopD a v) k)).
  rewrite (NodeC_lop a v k).
  apply Himp. intro y.
  exact (Hk (sg (sA F) (fun a => sB F a) a y) eq_refl).
- change (Q (NCF (lretD v) k)).
  rewrite (ret_tree_any (sA F) (sLf F) (sBf F) D v k).
  exact (Hpure v).
Qed.

End Cases.
