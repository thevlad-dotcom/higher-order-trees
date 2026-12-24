From Stdlib Require Import FunctionalExtensionality ProofIrrelevance Eqdep Arith.
From HO Require Export NTreeEq.

Unset Implicit Arguments.

(* the trees of a system: cases, order, fold, and the copy *)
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
Local Abbreviation SF := (NSF A SL SB D).
Local Abbreviation fold := (fonc (tfoldC A SL SB D)).
Local Abbreviation unfold := (fonc (tunfoldC A SL SB D)).
Local Abbreviation tb := (tbot A SL SB D).
Local Abbreviation ret := (tret A SL SB D).
Local Abbreviation node := (tnode A SL SB D).

Lemma tree_fold_unfold (t : T) : fold (unfold t) = t.
Proof.
exact (sys_fold_unfold DCPO (ntree_padm A SL SB) D t).
Qed.

Lemma tree_unfold_fold (s : FT) : unfold (fold s) = s.
Proof.
exact (sys_unfold_fold DCPO (ntree_padm A SL SB) D s).
Qed.

(* the order of the trees is that of their unfoldings *)
Lemma tree_le (t t' : T) : t <= t' <-> unfold t <= unfold t'.
Proof.
split; intro H.
- exact (continuous_implies_monotonic _ (cont (tunfoldC A SL SB D)) _ _ H).
- rewrite <- (tree_fold_unfold t), <- (tree_fold_unfold t').
  exact (continuous_implies_monotonic _ (cont (tfoldC A SL SB D)) _ _ H).
Qed.

Lemma fold_lbot : fold lbot = tb.
Proof.
exact (tfold_lbot A SL SB D).
Qed.

(* a tree is undefined, a return or an operation node *)
Theorem tree_cases (t : T) :
t = tb \/ (exists x, t = ret x) \/
(exists a (u : L a) (k : CONT (B a) T), t = node a u k).
Proof.
rewrite <- (tree_fold_unfold t).
destruct (unfold t) as [([ | ] & x) | ]; [ | destruct x as (a & (u & k)) | ].
- right. left. exists x. reflexivity.
- right. right. exists a, u, k. reflexivity.
- left. exact fold_lbot.
Qed.

(* the three kinds of trees are distinct *)
Lemma ret_not_bot (x : D) : ret x <> tb.
Proof.
intro H. apply (f_equal unfold) in H.
rewrite tunfold_ret, tunfold_bot in H. discriminate H.
Qed.

Lemma node_not_bot (a : A) (u : L a) (k : CONT (B a) T) : node a u k <> tb.
Proof.
intro H. apply (f_equal unfold) in H.
rewrite tunfold_node, tunfold_bot in H. discriminate H.
Qed.

Lemma ret_not_node (x : D) (a : A) (u : L a) (k : CONT (B a) T) :
ret x <> node a u k.
Proof.
intro H. apply (f_equal unfold) in H.
rewrite tunfold_ret, tunfold_node in H. discriminate H.
Qed.

(* a return determines its value, a node its operation, argument and continuation *)
Lemma ret_inj (x x' : D) : ret x = ret x' -> x = x'.
Proof.
intro H. apply (f_equal unfold) in H.
rewrite !tunfold_ret in H.
apply (f_equal (fun o : FT => match o with
  | lift s => scase SF _ (fun y => Some y) (fun _ => None) s
  | lbot => None end)) in H.
injection H as H. exact H.
Qed.

Lemma node_name (a a' : A) (u : L a) (u' : L a') (k : CONT (B a) T)
(k' : CONT (B a') T) : node a u k = node a' u' k' -> a = a'.
Proof.
intro H. apply (f_equal unfold) in H.
rewrite !tunfold_node in H.
apply (f_equal (fun o : FT => match o with
  | lift s => scase SF _ (fun _ => None) (fun p => Some (projT1 p)) s
  | lbot => None end)) in H.
injection H as H. exact H.
Qed.

Lemma node_inj (a : A) (u u' : L a) (k k' : CONT (B a) T) :
node a u k = node a u' k' -> u = u' /\ k = k'.
Proof.
intro H. apply (f_equal unfold) in H.
rewrite !tunfold_node in H.
apply (f_equal (fun o : FT => match o with
  | lift s => scase SF _ (fun _ => None) (fun p => Some p) s
  | lbot => None end)) in H.
injection H as Hu Hk. apply inj_pair2 in Hu. apply inj_pair2 in Hk.
split; [exact Hu | exact Hk].
Qed.

(* the order on each kind of tree *)
Lemma bot_le (t : T) : tb <= t.
Proof.
apply @bot_least.
Qed.

Lemma le_bot (t : T) : t <= tb -> t = tb.
Proof.
intro H. apply antisym; [exact H | apply bot_le].
Qed.

Local Abbreviation SD := (NSD A SL SB D).

Lemma ft_le (s s' : SD) : ord (p := FT) (lift s) (lift s') <-> s <= s'.
Proof.
exact (lift_le_lift SD s s').
Qed.

Lemma ft_not_le_lbot (s : SD) : ~ ord (p := FT) (lift s) lbot.
Proof.
exact (lift_not_le_lbot SD s).
Qed.

Lemma ret_le (x x' : D) : ret x <= ret x' <-> x <= x'.
Proof.
rewrite tree_le, !tunfold_ret, ft_le. exact (sinl_le SF x x').
Qed.

Lemma node_le (a : A) (u u' : L a) (k k' : CONT (B a) T) :
node a u k <= node a u' k' <-> u <= u' /\ forall b, fonc k b <= fonc k' b.
Proof.
rewrite tree_le, !tunfold_node, ft_le. split; intro H.
- apply (sg_le_same A NF a (u, k) (u', k')). exact (proj1 (sinr_le SF _ _) H).
- apply (sinr_le SF). exact (proj2 (sg_le_same A NF a (u, k) (u', k')) H).
Qed.

Lemma ret_le_inv (x : D) (t : T) :
ret x <= t -> exists x', t = ret x' /\ x <= x'.
Proof.
intro H. destruct (tree_cases t) as [-> | [(x' & ->) | (a & u & k & ->)]].
- apply le_bot in H. exfalso. exact (ret_not_bot x H).
- exists x'. split; [reflexivity | now apply ret_le].
- exfalso. rewrite tree_le, tunfold_ret, tunfold_node, ft_le in H.
  exact (sinl_not_le_sinr SF _ _ H).
Qed.

Lemma node_le_inv (a : A) (u : L a) (k : CONT (B a) T) (t : T) :
node a u k <= t ->
exists (u' : L a) (k' : CONT (B a) T),
  t = node a u' k' /\ u <= u' /\ forall b, fonc k b <= fonc k' b.
Proof.
intro H. destruct (tree_cases t) as [-> | [(x' & ->) | (a' & u' & k' & ->)]].
- apply le_bot in H. exfalso. exact (node_not_bot a u k H).
- exfalso. rewrite tree_le, tunfold_ret, tunfold_node, ft_le in H.
  exact (sinr_not_le_sinl SF _ _ H).
- assert (Ha : a = a').
  { rewrite tree_le, !tunfold_node, ft_le in H. apply (sinr_le SF) in H.
    destruct (sg_le_inv_l A NF a (u, k) _ H) as (y & Hy & _).
    exact (f_equal (@projT1 _ _) (eq_sym Hy)). }
  subst a'. exists u', k'. split; [reflexivity | now apply node_le].
Qed.

(* fold: the undefined tree to the least element, a return by r, a node by g *)
Section Fold.

Variable Y : CPO.
Variable r : CONT D Y.
Variable g : forall a, CONT (PROD_DCPO (L a) (CONT_DCPO (B a) Y)) Y.

Local Abbreviation PH := (CONT T Y).

(* at a node: g applied to the argument and to phi after the continuation *)
Definition fnode (phi : PH) (p : SG A NF) : Y :=
fonc (g (projT1 p)) (fst (projT2 p), ccomp phi (snd (projT2 p))).

Lemma fnode_continuous (phi : PH) :
is_continuous (P1 := SG_DCPO A NF) (P2 := Y) (fnode phi).
Proof.
apply (sg_case_continuous A NF Y (fnode phi)). intro a.
exact (comp_is_continuous (P1 := NF a)
  (P2 := PROD_DCPO (L a) (CONT_DCPO (B a) Y)) (P3 := Y)
  (fonc (g a)) (fun x => (fst x, ccomp phi (snd x))) (cont (g a))
  (pairing_is_continuous (NF a) (L a) (CONT_DCPO (B a) Y) fst
     (fun x => ccomp phi (snd x))
     (fst_is_continuous (L a) (CONT_DCPO (B a) T))
     (comp_is_continuous (P1 := NF a) (P2 := CONT_DCPO (B a) T)
        (P3 := CONT_DCPO (B a) Y) (fun c => ccomp phi c) snd
        (ccomp_continuous_arg (B a) T Y phi)
        (snd_is_continuous (L a) (CONT_DCPO (B a) T))))).
Qed.

Definition fcase (phi : PH) (s : SD) : Y :=
scase SF Y (fonc r) (fnode phi) s.

Lemma fcase_continuous (phi : PH) :
is_continuous (P1 := SD) (P2 := Y) (fcase phi).
Proof.
exact (scase_is_continuous SF Y (fonc r) (fnode phi)
  (cont r) (fnode_continuous phi)).
Qed.

Definition fstep_fun (phi : PH) (t : T) : Y :=
sext SD Y (fcase phi) (unfold t).

Lemma fstep_fun_continuous (phi : PH) :
is_continuous (P1 := T) (P2 := Y) (fstep_fun phi).
Proof.
exact (comp_is_continuous (P1 := T) (P2 := LIFT_DCPO SD) (P3 := Y)
  (sext SD Y (fcase phi)) unfold
  (sext_continuous SD Y (fcase phi) (fcase_continuous phi))
  (cont (tunfoldC A SL SB D))).
Qed.

Definition fstep (phi : PH) : PH :=
@Build_CONT T Y (fstep_fun phi) (fstep_fun_continuous phi).

Lemma fstep_continuous :
is_continuous (P1 := CONT_CPO T Y) (P2 := CONT_CPO T Y) fstep.
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO T Y) (B := T) (C := Y)).
apply (exp_is_continuous (P := CONT_DCPO T Y) (A := T) (B := Y)).
intro t. unfold comp. cbn [fstep fonc]. unfold fstep_fun.
destruct (unfold t) as [([ | ] & p) | ]; cbn [sext fcase scase].
- apply (cst_is_continuous (P1 := CONT_DCPO T Y) (P2 := Y)).
- unfold fnode.
  exact (comp_is_continuous (P1 := CONT_DCPO T Y)
    (P2 := PROD_DCPO (L (projT1 p)) (CONT_DCPO (B (projT1 p)) Y)) (P3 := Y)
    (fonc (g (projT1 p)))
    (fun phi : PH => (fst (projT2 p), ccomp phi (snd (projT2 p))))
    (cont (g (projT1 p)))
    (pairing_is_continuous (CONT_DCPO T Y) (L (projT1 p))
       (CONT_DCPO (B (projT1 p)) Y) (fun _ => fst (projT2 p))
       (fun phi : PH => ccomp phi (snd (projT2 p)))
       (cst_is_continuous (P1 := CONT_DCPO T Y) (P2 := L (projT1 p))
          (fst (projT2 p)))
       (ccomp_continuous_fst (B (projT1 p)) T Y (snd (projT2 p))))).
- apply (cst_is_continuous (P1 := CONT_DCPO T Y) (P2 := Y)).
Qed.

Definition tfold : PH := ffix (X := CONT_CPO T Y) fstep.

Lemma tfold_step : fstep tfold = tfold.
Proof.
exact (ffix_fixpoint_eq (X := CONT_CPO T Y) fstep fstep_continuous).
Qed.

Lemma tfold_eq (t : T) : fonc tfold t = fstep_fun tfold t.
Proof.
rewrite <- tfold_step at 1. reflexivity.
Qed.

(* the three equations of fold *)
Theorem tfold_bot : fonc tfold tb = bot.
Proof.
rewrite tfold_eq. unfold fstep_fun. rewrite tunfold_bot. reflexivity.
Qed.

Theorem tfold_ret (x : D) : fonc tfold (ret x) = fonc r x.
Proof.
rewrite tfold_eq. unfold fstep_fun. rewrite tunfold_ret. reflexivity.
Qed.

Theorem tfold_node (a : A) (u : L a) (k : CONT (B a) T) :
fonc tfold (node a u k) = fonc (g a) (u, ccomp tfold k).
Proof.
rewrite tfold_eq. unfold fstep_fun. rewrite tunfold_node. reflexivity.
Qed.

End Fold.

(* the copy of a tree: the fold that rebuilds returns and nodes *)
Local Abbreviation TP := (T).

Lemma tret_continuous : is_continuous (P1 := D) (P2 := TP) ret.
Proof.
exact (comp_is_continuous (P1 := D) (P2 := LIFT_DCPO SD) (P3 := TP)
  fold (fun x => lift (sinl SF x)) (cont (tfoldC A SL SB D))
  (comp_is_continuous (P1 := D) (P2 := SD) (P3 := LIFT_DCPO SD)
     lift (sinl SF) (lift_continuous SD) (sinl_is_continuous SF))).
Qed.

Definition tretC : CONT D TP := @Build_CONT D TP ret tret_continuous.

Lemma tnode_continuous (a : A) :
is_continuous (P1 := NF a) (P2 := TP)
  (fun p => fold (lift (sinr SF (sg A NF a p)))).
Proof.
exact (comp_is_continuous (P1 := NF a) (P2 := LIFT_DCPO SD) (P3 := TP)
  fold (fun p => lift (sinr SF (sg A NF a p))) (cont (tfoldC A SL SB D))
  (comp_is_continuous (P1 := NF a) (P2 := SD) (P3 := LIFT_DCPO SD)
     lift (fun p => sinr SF (sg A NF a p)) (lift_continuous SD)
     (comp_is_continuous (P1 := NF a) (P2 := SG_DCPO A NF) (P3 := SD)
        (sinr SF) (sg A NF a) (sinr_is_continuous SF)
        (sg_continuous A NF a)))).
Qed.

Definition tnodeC (a : A) : CONT (PROD_DCPO (L a) (CONT_DCPO (B a) TP)) TP :=
@Build_CONT (NF a) TP (fun p => fold (lift (sinr SF (sg A NF a p))))
  (tnode_continuous a).

Definition copy : CONT T TP := tfold TP tretC tnodeC.

Lemma copy_bot : fonc copy tb = tb.
Proof.
exact (tfold_bot TP tretC tnodeC).
Qed.

Lemma copy_ret (x : D) : fonc copy (ret x) = ret x.
Proof.
exact (tfold_ret TP tretC tnodeC x).
Qed.

Lemma copy_node (a : A) (u : L a) (k : CONT (B a) T) :
fonc copy (node a u k) = node a u (ccomp copy k).
Proof.
exact (tfold_node TP tretC tnodeC a u k).
Qed.

Local Abbreviation CT := (CONT_CPO (TP) (TP)).
Local Abbreviation PS := (fstep TP tretC tnodeC).

Lemma ps_bot (psi : CONT T TP) : fonc (PS psi) tb = tb.
Proof.
change (fstep_fun TP tretC tnodeC psi tb = tb). unfold fstep_fun.
rewrite tunfold_bot. reflexivity.
Qed.

Lemma ps_ret (psi : CONT T TP) (x : D) : fonc (PS psi) (ret x) = ret x.
Proof.
change (fstep_fun TP tretC tnodeC psi (ret x) = ret x). unfold fstep_fun.
rewrite tunfold_ret. reflexivity.
Qed.

Lemma ps_node (psi : CONT T TP) (a : A) (u : L a) (k : CONT (B a) T) :
fonc (PS psi) (node a u k) = node a u (ccomp psi k).
Proof.
change (fstep_fun TP tretC tnodeC psi (node a u k) = node a u (ccomp psi k)).
unfold fstep_fun. rewrite tunfold_node. reflexivity.
Qed.

(* the copy is below the identity *)
Lemma copy_le (t : T) : fonc copy t <= t.
Proof.
revert t.
apply (ffix_ind (X := CT) PS (fun psi => forall t, fonc psi t <= t)).
- apply continuous_implies_monotonic. apply fstep_continuous.
- apply (admissible_forall (X := CONT_DCPO T TP)
    (fun t psi => fonc psi t <= t)).
  intro t. exact (admissible_le (X := CONT_DCPO T TP) (Y := TP)
    (fun psi => fonc psi t) t (eval_at_continuous T TP t)).
- intro t. apply @bot_least.
- intros psi IH t.
  destruct (tree_cases t) as [-> | [(x & ->) | (a & u & k & ->)]].
  + rewrite ps_bot. apply refl.
  + rewrite ps_ret. apply refl.
  + rewrite ps_node. apply node_le. split; [apply refl | ].
    intro b. exact (IH (fonc k b)).
Qed.

End Iface.

(* every tree is its copy: by the canonicity of the system *)
Section Canon.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.

Local Abbreviation TT := (NTS A SL SB).

(* the copies, at every domain of values *)
Definition copies : FEND DCPO TT := fun D => copy A SL SB D.

Lemma copies_le (D : DCPO) (t : TT D) :
fonc (copies D) t <= fonc (fend_id DCPO TT D) t.
Proof.
exact (copy_le A SL SB D t).
Qed.

Lemma act_copies_le (G : SADM DCPO) (u : sob DCPO G TT) :
fonc (sact DCPO G TT copies) u <= u.
Proof.
apply (trans _ (fonc (sact DCPO G TT (fend_id DCPO TT)) u)).
- apply sact_mono. exact copies_le.
- rewrite sact_id. apply refl.
Qed.

(* delta of the copies is below the copies *)
Lemma delta_copies (D : DCPO) (t : TT D) :
fonc (Sdelta DCPO (ntree_padm A SL SB) copies D) t <= fonc (copies D) t.
Proof.
change (fonc (tfoldC A SL SB D)
  (fonc (sact DCPO (ntree_padm A SL SB D) TT copies)
     (fonc (tunfoldC A SL SB D) t)) <= fonc (copy A SL SB D) t).
destruct (tree_cases A SL SB D t) as [-> | [(x & ->) | (a & u & k & ->)]].
- rewrite tunfold_bot.
  change (fonc (tfoldC A SL SB D) lbot <= fonc (copy A SL SB D) (tbot A SL SB D)).
  rewrite tfold_lbot. apply bot_le.
- rewrite tunfold_ret, copy_ret.
  change (tret A SL SB D x <= tret A SL SB D x). apply refl.
- rewrite tunfold_node, copy_node.
  change (tnode A SL SB D a (fonc (sact DCPO (SL a) TT copies) u)
      (ccomp (copies D) (ccomp k (sact DCPO (SB a) TT copies))) <=
    tnode A SL SB D a u (ccomp (copy A SL SB D) k)).
  apply node_le. split; [apply act_copies_le | ].
  intro b.
  change (fonc (copy A SL SB D) (fonc k (fonc (sact DCPO (SB a) TT copies) b)) <=
    fonc (copy A SL SB D) (fonc k b)).
  apply (continuous_implies_monotonic _ (cont (copy A SL SB D))).
  apply (continuous_implies_monotonic _ (cont k)).
  apply act_copies_le.
Qed.

Lemma le_copy (D : DCPO) (t : NT A SL SB D) : t <= fonc (copy A SL SB D) t.
Proof.
exact (sys_delta_least DCPO (ntree_padm A SL SB) copies delta_copies D t).
Qed.

(* the identity is the least fixed point of the copy step *)
Theorem copy_id (D : DCPO) (t : NT A SL SB D) : fonc (copy A SL SB D) t = t.
Proof.
apply antisym; [apply copy_le | apply le_copy].
Qed.

End Canon.
