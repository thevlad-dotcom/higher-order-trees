From Stdlib Require Import FunctionalExtensionality ProofIrrelevance Eqdep Arith.
From HO Require Export TreeEq DomEqCanon.

Unset Implicit Arguments.

(* the interface of the trees built by one equation *)
Section Iface.

Variable A : Type.
Variables GL GB : A -> ADM.
Variable D : DCPO.

Local Abbreviation G := (tree_padm A GL GB D).
Local Abbreviation T := (TS A GL GB D).
Local Abbreviation FT := (pob G T).
Local Abbreviation L := (fun a => ob (GL a) T).
Local Abbreviation B := (fun a => ob (GB a) T).
Local Abbreviation NF := (fun a => ob (prod_adm (GL a) (fun_adm (GB a) par_padm)) T).
Local Abbreviation SF := (sum_fam (const_adm D) (node_adm A GL GB) T).
Local Abbreviation fold := (fonc (tfoldC A GL GB D)).
Local Abbreviation unfold := (fonc (tunfoldC A GL GB D)).
Local Abbreviation tb := (tbot A GL GB D).
Local Abbreviation ret := (tret A GL GB D).
Local Abbreviation node := (tnode A GL GB D).

Lemma tree_fold_unfold (t : T) : fold (unfold t) = t.
Proof.
exact (sfold_unfold G t).
Qed.

Lemma tree_unfold_fold (s : FT) : unfold (fold s) = s.
Proof.
exact (sunfold_fold G s).
Qed.

(* the order of the trees is that of their unfoldings *)
Lemma tree_le (t t' : T) : t <= t' <-> unfold t <= unfold t'.
Proof.
split; intro H.
- exact (continuous_implies_monotonic _ (cont (tunfoldC A GL GB D)) _ _ H).
- rewrite <- (tree_fold_unfold t), <- (tree_fold_unfold t').
  exact (continuous_implies_monotonic _ (cont (tfoldC A GL GB D)) _ _ H).
Qed.

Lemma fold_lbot : fold lbot = tb.
Proof.
exact (sfold_bot G).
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

Local Abbreviation SD := (ob (sum_adm (const_adm D) (node_adm A GL GB)) T).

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
  (cont (tunfoldC A GL GB D))).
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
  fold (fun x => lift (sinl SF x)) (cont (tfoldC A GL GB D))
  (comp_is_continuous (P1 := D) (P2 := SD) (P3 := LIFT_DCPO SD)
     lift (sinl SF) (lift_continuous SD) (sinl_is_continuous SF))).
Qed.

Definition tretC : CONT D TP := @Build_CONT D TP ret tret_continuous.

Lemma tnode_continuous (a : A) :
is_continuous (P1 := NF a) (P2 := TP)
  (fun p => fold (lift (sinr SF (sg A NF a p)))).
Proof.
exact (comp_is_continuous (P1 := NF a) (P2 := LIFT_DCPO SD) (P3 := TP)
  fold (fun p => lift (sinr SF (sg A NF a p))) (cont (tfoldC A GL GB D))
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

(* every tree is below its copy: by its approximations through the levels *)
Local Abbreviation qn := (fun n => ep_lim (fun n0 => gDn (pob G) n0)
  (gpn (pob G) (ar G)) n).

Lemma emb_pbot (X Y : CPO) (p : EP X Y) : fonc (emb p) (@bot X) <= @bot Y.
Proof.
apply (trans _ (fonc (emb p) (fonc (prj p) (@bot Y)))).
- apply (continuous_implies_monotonic _ (cont (emb p))). apply @bot_least.
- apply emb_prj.
Qed.

Lemma level_le_copy (n : nat) (t : T) :
fonc (emb (qn n)) (fonc (prj (qn n)) t) <= fonc copy t.
Proof.
revert t. induction n as [|n IH]; intro t.
- apply (trans _ (@bot T)); [ | apply @bot_least].
  destruct (fonc (prj (qn 0)) t).
  exact (emb_pbot UP T (qn 0)).
- rewrite <- (alpha_level (pob G) (ar G) (ar_comp G) (ar_lub G) n).
  change (fold (fonc (emb (grn (pob G) (ar G) n))
    (fonc (prj (grn (pob G) (ar G) n)) (unfold t))) <= fonc copy t).
  destruct (tree_cases t) as [-> | [(x & ->) | (a & u & k & ->)]].
  + rewrite tunfold_bot. change (fold lbot <= fonc copy tb).
    rewrite fold_lbot. apply bot_le.
  + rewrite tunfold_ret, copy_ret. change (ret x <= ret x). apply refl.
  + rewrite tunfold_node, copy_node.
    rewrite tree_le, tree_unfold_fold, tunfold_node.
    apply (proj2 (ft_le _ _)).
    apply (proj2 (sinr_le SF _ _)).
    apply (proj2 (sg_le_same A NF a _ _)).
    split.
    * apply emb_prj.
    * intro b. cbn.
      apply (trans _ (fonc copy (fonc k
        (fonc (emb (ar (GB a) (gDn (pob G) n) T (qn n)))
           (fonc (prj (ar (GB a) (gDn (pob G) n) T (qn n))) b))))).
      -- apply IH.
      -- apply (continuous_implies_monotonic _ (cont copy)).
         apply (continuous_implies_monotonic _ (cont k)).
         apply emb_prj.
Qed.

Lemma le_copy (t : T) : t <= fonc copy t.
Proof.
apply (proj2 (gq_lub (pob G) (ar G) t)).
intros y (n & ->). apply level_le_copy.
Qed.

(* the identity is the least fixed point of the copy step *)
Theorem copy_id (t : T) : fonc copy t = t.
Proof.
apply antisym; [apply copy_le | apply le_copy].
Qed.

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
