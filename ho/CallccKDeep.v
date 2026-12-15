(* An induction principle on trees that goes inside call/cc bodies. *)
From Stdlib Require Import FunctionalExtensionality.
From HO Require Import CallccKGen.

Unset Implicit Arguments.

Section Deep.

Variable D : DCPO.
Variable ansA : PADM.
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL D ansA) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB D) GB2).
Local Abbreviation T := (TS SA GL GB D).
Local Abbreviation L := (fun a => ob (GL a) T).
Local Abbreviation B := (fun a => ob (GB a) T).
Local Abbreviation NF := (fun a => ob (prod_adm (GL a) (fun_adm (GB a) par_padm)) T).
Local Abbreviation SD := (ob (sum_adm (const_adm D) (node_adm SA GL GB)) T).
Local Abbreviation SF := (sum_fam (const_adm D) (node_adm SA GL GB) T).
Local Abbreviation G := (tree_padm SA GL GB D).
Local Abbreviation FT := (pob G T).
Local Abbreviation unfold := (fonc (tunfoldC SA GL GB D)).
Local Abbreviation fold := (fonc (tfoldC SA GL GB D)).
Local Abbreviation tb := (tbot SA GL GB D).
Local Abbreviation ret := (tret SA GL GB D).
Local Abbreviation node := (tnode SA GL GB D).
Local Abbreviation KA := (ob (kA D ansA) T).

(* the argument of an operation, with f applied to the values of call/cc bodies *)
Definition mapArg (f : CONT T T) (a : SA) : L a -> L a :=
match a as a' return L a' -> L a' with
| inl c =>
    match c as c' return L (inl c') -> L (inl c') with
    | Callcc => fun h => ccomp f h
    | Abort => fun o => o
    end
| inr _ => fun u => u
end.

Lemma mapArg_cont_u (f : CONT T T) (a : SA) :
is_continuous (P1 := L a) (P2 := L a) (mapArg f a).
Proof.
destruct a as [[ | ] | a]; cbn [mapArg].
- exact (ccomp_continuous_arg KA T T f).
- exact (id_is_continuous (P := L (inl Abort))).
- exact (id_is_continuous (P := L (inr a))).
Qed.

Lemma mapArg_cont_f (a : SA) (u : L a) :
is_continuous (P1 := CONT_DCPO T T) (P2 := L a) (fun f => mapArg f a u).
Proof.
destruct a as [[ | ] | a]; cbn [mapArg].
- exact (ccomp_continuous_fst KA T T u).
- apply (cst_is_continuous (P1 := CONT_DCPO T T) (P2 := L (inl Abort))).
- apply (cst_is_continuous (P1 := CONT_DCPO T T) (P2 := L (inr a))).
Qed.

(* one step of the deep copy: f on the subtrees and on the bodies *)
Definition pnode (f : CONT T T) (p : SG SA NF) : T :=
node (projT1 p) (mapArg f (projT1 p) (fst (projT2 p)))
  (ccomp f (snd (projT2 p))).

Lemma pnode_cont_p (f : CONT T T) :
is_continuous (P1 := SG_DCPO SA NF) (P2 := T) (pnode f).
Proof.
apply (sg_case_continuous SA NF T (pnode f)). intro a.
unfold pnode, sg. cbn [projT1 projT2].
exact (comp_is_continuous (P1 := NF a)
  (P2 := PROD_DCPO (L a) (CONT_DCPO (B a) T)) (P3 := T)
  (fonc (tnodeC SA GL GB D a)) (fun x => (mapArg f a (fst x), ccomp f (snd x)))
  (cont (tnodeC SA GL GB D a))
  (pairing_is_continuous (NF a) (L a) (CONT_DCPO (B a) T)
     (fun x => mapArg f a (fst x)) (fun x => ccomp f (snd x))
     (comp_is_continuous (P1 := NF a) (P2 := L a) (P3 := L a) (mapArg f a) fst
        (mapArg_cont_u f a) (fst_is_continuous (L a) (CONT_DCPO (B a) T)))
     (comp_is_continuous (P1 := NF a) (P2 := CONT_DCPO (B a) T)
        (P3 := CONT_DCPO (B a) T) (fun c => ccomp f c) snd
        (ccomp_continuous_arg (B a) T T f)
        (snd_is_continuous (L a) (CONT_DCPO (B a) T))))).
Qed.

Lemma pnode_cont_f (p : SG SA NF) :
is_continuous (P1 := CONT_DCPO T T) (P2 := T) (fun f => pnode f p).
Proof.
destruct p as (a & (u & k)). unfold pnode. cbn [projT1 projT2 fst snd].
exact (comp_is_continuous (P1 := CONT_DCPO T T)
  (P2 := PROD_DCPO (L a) (CONT_DCPO (B a) T)) (P3 := T)
  (fonc (tnodeC SA GL GB D a)) (fun f => (mapArg f a u, ccomp f k))
  (cont (tnodeC SA GL GB D a))
  (pairing_is_continuous (CONT_DCPO T T) (L a) (CONT_DCPO (B a) T)
     (fun f => mapArg f a u) (fun f => ccomp f k)
     (mapArg_cont_f a u) (ccomp_continuous_fst (B a) T T k))).
Qed.

Definition pcase (f : CONT T T) (s : SD) : T :=
scase SF T ret (pnode f) s.

Lemma pcase_cont_s (f : CONT T T) :
is_continuous (P1 := SD) (P2 := T) (pcase f).
Proof.
exact (scase_is_continuous SF T ret (pnode f)
  (tret_continuous SA GL GB D) (pnode_cont_p f)).
Qed.

Definition Psi_fun (f : CONT T T) (t : T) : T := sext SD T (pcase f) (unfold t).

Lemma Psi_fun_cont (f : CONT T T) :
is_continuous (P1 := T) (P2 := T) (Psi_fun f).
Proof.
exact (comp_is_continuous (P1 := T) (P2 := LIFT_DCPO SD) (P3 := T)
  (sext SD T (pcase f)) unfold
  (sext_continuous SD T (pcase f) (pcase_cont_s f))
  (cont (tunfoldC SA GL GB D))).
Qed.

Definition Psi (f : CONT T T) : CONT T T :=
@Build_CONT T T (Psi_fun f) (Psi_fun_cont f).

Lemma Psi_continuous :
is_continuous (P1 := CONT_DCPO T T) (P2 := CONT_DCPO T T) Psi.
Proof.
apply (into_cont (CONT_DCPO T T) T T). intro t.
change (is_continuous (P1 := CONT_DCPO T T) (P2 := T)
  (fun f => sext SD T (pcase f) (unfold t))).
destruct (unfold t) as [([ | ] & p) | ]; cbn [sext pcase scase].
- apply (cst_is_continuous (P1 := CONT_DCPO T T) (P2 := T)).
- exact (pnode_cont_f p).
- apply (cst_is_continuous (P1 := CONT_DCPO T T) (P2 := T)).
Qed.

Lemma Psi_bot (f : CONT T T) : fonc (Psi f) tb = tb.
Proof.
change (sext SD T (pcase f) (unfold tb) = tb).
rewrite tunfold_bot. reflexivity.
Qed.

Lemma Psi_ret (f : CONT T T) (x : D) : fonc (Psi f) (ret x) = ret x.
Proof.
change (sext SD T (pcase f) (unfold (ret x)) = ret x).
rewrite tunfold_ret. reflexivity.
Qed.

Lemma Psi_node (f : CONT T T) (a : SA) (u : L a) (k : CONT (B a) T) :
fonc (Psi f) (node a u k) = node a (mapArg f a u) (ccomp f k).
Proof.
change (sext SD T (pcase f) (unfold (node a u k)) = node a (mapArg f a u) (ccomp f k)).
rewrite tunfold_node. reflexivity.
Qed.

(* the deep copy *)
Definition deepC : CONT T T := ffix (X := CONT_CPO T T) Psi.

Lemma deep_fix : Psi deepC = deepC.
Proof.
exact (ffix_fixpoint_eq (X := CONT_CPO T T) Psi Psi_continuous).
Qed.

Lemma deep_node (a : SA) (u : L a) (k : CONT (B a) T) :
fonc deepC (node a u k) = node a (mapArg deepC a u) (ccomp deepC k).
Proof.
exact (eq_trans (f_equal (fun h : CONT T T => fonc h (node a u k))
  (eq_sym deep_fix)) (Psi_node deepC a u k)).
Qed.

Lemma mapArg_le (f : CONT T T) (a : SA) (u : L a) :
(forall t, fonc f t <= t) -> mapArg f a u <= u.
Proof.
intro Hf. destruct a as [[ | ] | a]; cbn [mapArg].
- intro c. apply Hf.
- apply refl.
- apply refl.
Qed.

(* the deep copy is below the identity *)
Lemma deep_le (t : T) : fonc deepC t <= t.
Proof.
revert t.
apply (ffix_ind (X := CONT_CPO T T) Psi (fun f => forall t, fonc f t <= t)).
- apply continuous_implies_monotonic. apply Psi_continuous.
- apply (admissible_forall (X := CONT_DCPO T T) (fun t f => fonc f t <= t)).
  intro t. exact (admissible_le (X := CONT_DCPO T T) (Y := T)
    (fun f => fonc f t) t (eval_at_continuous T T t)).
- intro t. apply @bot_least.
- intros f IH t.
  destruct (tree_cases SA GL GB D t) as [-> | [(x & ->) | (a & u & k & ->)]].
  + rewrite Psi_bot. apply refl.
  + rewrite Psi_ret. apply refl.
  + rewrite Psi_node. apply (proj2 (node_le SA GL GB D a _ _ _ _)). split.
    * now apply mapArg_le.
    * intro b. apply IH.
Qed.

Lemma deep_ret (x : D) : fonc deepC (ret x) = ret x.
Proof.
exact (eq_trans (f_equal (fun h : CONT T T => fonc h (ret x))
  (eq_sym deep_fix)) (Psi_ret deepC x)).
Qed.

Local Abbreviation qn n :=
  (ep_lim (fun n0 => gDn (pob G) n0) (gpn (pob G) (ar G)) n).

(* every level of a tree is below its deep copy *)
Lemma level_le_deep (n : nat) (t : T) :
fonc (emb (qn n)) (fonc (prj (qn n)) t) <= fonc deepC t.
Proof.
revert t. induction n as [|n IH]; intro t.
- apply (trans _ (@bot T)); [ | apply @bot_least].
  destruct (fonc (prj (qn 0)) t).
  exact (emb_pbot UP T (qn 0)).
- rewrite <- (alpha_level (pob G) (ar G) (ar_comp G) (ar_lub G) n).
  change (fold (fonc (emb (grn (pob G) (ar G) n))
    (fonc (prj (grn (pob G) (ar G) n)) (unfold t))) <= fonc deepC t).
  destruct (tree_cases SA GL GB D t) as [-> | [(x & ->) | (a & u & k & ->)]].
  + rewrite tunfold_bot. change (fold lbot <= fonc deepC tb).
    rewrite (fold_lbot SA GL GB D). apply (bot_le SA GL GB D).
  + rewrite tunfold_ret, deep_ret. change (ret x <= ret x). apply refl.
  + rewrite tunfold_node, deep_node.
    rewrite (tree_le SA GL GB D), (tree_unfold_fold SA GL GB D), tunfold_node.
    apply (proj2 (ft_le SA GL GB D _ _)).
    apply (proj2 (sinr_le SF _ _)).
    apply (proj2 (sg_le_same SA NF a _ _)).
    split.
    * destruct a as [[ | ] | a]; cbn [mapArg].
      -- intro c.
         change (fonc (emb (qn n)) (fonc (prj (qn n)) (fonc u
           (fonc (emb (ar (kA D ansA) (gDn (pob G) n) T (qn n)))
              (fonc (prj (ar (kA D ansA) (gDn (pob G) n) T (qn n))) c))))
           <= fonc deepC (fonc u c)).
         apply (trans _ (fonc (emb (qn n)) (fonc (prj (qn n)) (fonc u c)))).
         ++ apply (continuous_implies_monotonic _ (cont (emb (qn n)))).
            apply (continuous_implies_monotonic _ (cont (prj (qn n)))).
            apply (continuous_implies_monotonic _ (cont u)).
            apply emb_prj.
         ++ apply IH.
      -- apply emb_prj.
      -- apply emb_prj.
    * intro b. cbn.
      apply (trans _ (fonc deepC (fonc k
        (fonc (emb (ar (GB a) (gDn (pob G) n) T (qn n)))
           (fonc (prj (ar (GB a) (gDn (pob G) n) T (qn n))) b))))).
      -- apply IH.
      -- apply (continuous_implies_monotonic _ (cont deepC)).
         apply (continuous_implies_monotonic _ (cont k)).
         apply emb_prj.
Qed.

(* every tree is below its deep copy *)
Lemma le_deep (t : T) : t <= fonc deepC t.
Proof.
apply (proj2 (gq_lub (pob G) (ar G) t)).
intros y (n & ->). apply level_le_deep.
Qed.

(* the deep copy is the identity *)
Theorem deep_id (t : T) : fonc deepC t = t.
Proof.
apply antisym; [apply deep_le | apply le_deep].
Qed.

(* induction on trees, inside the kids and inside the call/cc bodies *)
Theorem deep_ind (P : T -> Prop) :
admissible (X := T) P ->
P tb ->
(forall x, P (ret x)) ->
(forall (u : CONT KA T) (k : CONT D T),
  (forall c, P (fonc u c)) -> (forall d, P (fonc k d)) ->
  P (node (inl Callcc) u k)) ->
(forall (o : L (inl Abort)) (k : CONT (B (inl Abort)) T),
  P (node (inl Abort) o k)) ->
(forall (a : A2) (u : L (inr a)) (k : CONT (B (inr a)) T),
  (forall b, P (fonc k b)) -> P (node (inr a) u k)) ->
forall t, P t.
Proof.
intros Hadm Hb Hr Hc Ht He t.
rewrite <- (deep_id t). revert t.
apply (ffix_ind (X := CONT_CPO T T) Psi (fun f => forall t, P (fonc f t))).
- apply continuous_implies_monotonic. apply Psi_continuous.
- apply (admissible_forall (X := CONT_DCPO T T) (fun t f => P (fonc f t))).
  intro t. exact (admissible_comp (CONT_DCPO T T) T P (fun f => fonc f t)
    Hadm (eval_at_continuous T T t)).
- intro t. exact Hb.
- intros f IH t.
  destruct (tree_cases SA GL GB D t) as [-> | [(x & ->) | (a & u & k & ->)]].
  + rewrite Psi_bot. exact Hb.
  + rewrite Psi_ret. apply Hr.
  + rewrite Psi_node. destruct a as [[ | ] | a]; cbn [mapArg].
    * apply Hc; intro; apply IH.
    * apply Ht.
    * apply He. intro b. apply IH.
Qed.

End Deep.

(* the same induction, on programs *)
Local Transparent IT.

Section DeepPR.

Variable D : DCPO.
Variable ansA : PADM.
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL D ansA) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB D) GB2).
Local Abbreviation T := (TS SA GL GB D).
Local Abbreviation ST := (GSigT SA GL GB D).
Local Abbreviation PR := (Compat.itree ST D).
Local Abbreviation LT := (GSL SA GL T).
Local Abbreviation BT := (GSB SA GB T).
Local Abbreviation toT := (gof_tree SA GL GB D).
Local Abbreviation ofT := (gas_tree SA GL GB D).
Local Abbreviation toTC := (gfoldTC SA GL GB D).
Local Abbreviation ofTC := (gunfoldTC SA GL GB D).
Local Abbreviation R := (pob ansA T).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation callccK := (CallccKGen.callccK D ansA A2 GL2 GB2).

Lemma toT_impureC (a : SA) (u : LT a) (k : CONT (BT a) PR) :
toT (impureC ST D a u k) = tnode SA GL GB D a u (ccomp toTC k).
Proof.
change (fonc (alpha SA GL GB D)
  (tnode SA (fun a => const_adm (LT a)) (fun a => const_adm (BT a)) D a u
     (ccomp (sgextC SA BT PR a k) (sgC SA BT a))) =
  tnode SA GL GB D a u (ccomp toTC k)).
rewrite alpha_node. f_equal.
apply CONT_equal. extensionality b. cbn.
rewrite (sgext_at SA (fun a => BT a) PR a (fonc k) b). reflexivity.
Qed.

Lemma toT_pure (x : D) : toT (pure ST D x) = tret SA GL GB D x.
Proof.
exact (alpha_ret SA GL GB D x).
Qed.

Lemma toT_fbot : toT (fbot ST D) = tbot SA GL GB D.
Proof.
exact (alpha_bot SA GL GB D).
Qed.

Lemma ofT_node (a : SA) (u : LT a) (k : CONT (BT a) T) :
ofT (tnode SA GL GB D a u k) = impureC ST D a u (ccomp ofTC k).
Proof.
rewrite <- (gas_of_tree SA GL GB D (impureC ST D a u (ccomp ofTC k))).
f_equal. rewrite toT_impureC. f_equal.
apply CONT_equal. extensionality b. cbn. symmetry. apply gof_as_tree.
Qed.

(* induction on programs, inside the subtrees and inside the call/cc bodies *)
Theorem deep_ind_PR (Q : PR -> Prop) :
admissible (X := PR) Q ->
Q (fbot ST D) ->
(forall x, Q (pure ST D x)) ->
(forall (h : CONT KD T) (k : CONT D PR),
  (forall c, Q (ofT (fonc h c))) -> (forall d, Q (fonc k d)) ->
  Q (callccK h k)) ->
(forall (o : LT (inl Abort)) (k : CONT (BT (inl Abort)) PR),
  Q (impureC ST D (inl Abort) o k)) ->
(forall (a : A2) (u : LT (inr a)) (k : CONT (BT (inr a)) PR),
  (forall b, Q (fonc k b)) -> Q (impureC ST D (inr a) u k)) ->
forall m, Q m.
Proof.
intros Hadm Hb Hr Hc Ht He m.
rewrite <- (gas_of_tree SA GL GB D m).
apply (deep_ind D ansA A2 GL2 GB2 (fun t => Q (ofT t))).
- exact (admissible_comp T PR Q ofT Hadm (cont ofTC)).
- rewrite <- toT_fbot, gas_of_tree. exact Hb.
- intro x. rewrite <- toT_pure, gas_of_tree. apply Hr.
- intros u k Hu Hk. rewrite ofT_node. apply Hc; [exact Hu | ].
  intro d. apply Hk.
- intros o k. rewrite ofT_node. apply Ht.
- intros a u k Hk. rewrite ofT_node. apply He. intro b. apply Hk.
Qed.

End DeepPR.
