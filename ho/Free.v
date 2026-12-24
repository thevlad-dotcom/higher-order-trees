From Stdlib Require Import Classical FunctionalExtensionality
 ProofIrrelevance.
From Stdlib Require Export FunctionalExtensionality PropExtensionality.
From Domain Require Export ContSum EqOrder Kleene.
From Monad Require Export Monad.
From HO Require Export ITree.


(* interpreting the new interaction trees in a monad *)
Section Free.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).
Variable M : MONAD.

(* the interpretation of each operation *)
Variable hd : forall a, CONT (L a) (M (B a)).

Local Coercion cont_fun : CONT >-> Funclass.
Local Abbreviation P := (Pos A B).
Local Abbreviation ITD := (IT A SL SB).

Section Alg.

Variable D E : DCPO.
Variable r : CONT D (M E).

(* use r at a return, and the interpretation at an operation *)
Definition ga (l : Lab A L D) (k : CONT P (M E)) : M E :=
match l with
| existT _ o v =>
    match o return LabF A L D o -> M E with
    | None => fun d => r d
    | Some a => fun u => bind M (B a) E (hd a u) (ccomp k (sgC A B a))
    end v
end.

Lemma ga_cont_k (l : Lab A L D) :
is_continuous (P1 := CONT_DCPO P (M E)) (P2 := M E) (ga l).
Proof.
destruct l as ([a|] & v); cbn [ga].
- exact (comp_is_continuous (P1 := CONT_DCPO P (M E))
    (P2 := CONT_DCPO (B a) (M E)) (P3 := M E)
    (fun k' => bind M (B a) E (hd a v) k')
    (fun k => ccomp k (sgC A B a))
    (bind_continuous_snd M (B a) E (hd a v))
    (ccomp_continuous_fst (B a) P (M E) (sgC A B a))).
- apply (cst_is_continuous (P1 := CONT_DCPO P (M E)) (P2 := M E)).
Qed.

Lemma ga_cont_l (k : CONT P (M E)) :
is_continuous (P1 := Lab A L D) (P2 := M E) (fun l => ga l k).
Proof.
apply (sg_case_continuous (option A) (LabF A L D) (M E)).
intros [a|]; unfold sg; cbn [ga].
- exact (comp_is_continuous (P1 := L a) (P2 := M (B a)) (P3 := M E)
    (fun m => bind M (B a) E m (ccomp k (sgC A B a))) (fonc (hd a))
    (bind_continuous_fst M (B a) E (ccomp k (sgC A B a)))
    (cont (hd a))).
- exact (cont r).
Qed.

Lemma ga_ext (l : Lab A L D) (k k' : CONT P (M E)) :
(forall x, ok A SL SB D l x -> k x = k' x) -> ga l k = ga l k'.
Proof.
destruct l as ([a|] & v); cbn [ga]; intro H; [|reflexivity].
f_equal. apply CONT_equal. extensionality b.
exact (H (sg A (fun a => B a) a b) eq_refl).
Qed.

Definition foldA : CONT (ITD D) (M E) :=
fold A SL SB D (M E)
  ga ga_cont_k ga_cont_l.

Lemma foldA_strict : foldA bot = bot.
Proof.
exact (fold_no_root A SL SB D (M E) ga ga_cont_k ga_cont_l _
  (Root_bot A SL SB D)).
Qed.

Lemma foldA_ret (d : D) : foldA (ret_tree A SL SB D d) = r d.
Proof.
exact (fold_root A SL SB D (M E) ga ga_cont_k ga_cont_l
  (ret_tree A SL SB D d) (lret A L D d)
  (Root_NodeC A SL SB D _ _)).
Qed.

Lemma foldA_vis (a : A) (u : L a) (k : CONT P (ITD D)) :
foldA (vis A SL SB D a u k) =
bind M (B a) E (hd a u) (ccomp (ccomp foldA k) (sgC A B a)).
Proof.
etransitivity.
{ exact (fold_root A SL SB D (M E) ga ga_cont_k ga_cont_l
    (vis A SL SB D a u k) (lop A L D a u)
    (Root_NodeC A SL SB D
      _ _)). }
apply (ga_ext (lop A L D a u)). intros x Hok.
change (foldA (Kid A SL SB D (vis A SL SB D a u k) x) = foldA (k x)).
f_equal.
exact (Kid_Node A SL SB D (lop A L D a u) (fonc k) (cont k) x Hok).
Qed.

End Alg.

Definition retM (D : DCPO) : CONT D (M D) :=
@Build_CONT D (M D) (ret M D) (ret_continuous M D).

(* the interpretation of trees: continuous by construction *)
Definition interp (D : DCPO) : CONT (ITD D) (M D) := foldA D D (retM D).

Theorem interp_strict (D : DCPO) : interp D bot = bot.
Proof.
apply foldA_strict.
Qed.

Theorem interp_ret (D : DCPO) (d : D) :
interp D (ret_tree A SL SB D d) = ret M D d.
Proof.
exact (foldA_ret D D (retM D) d).
Qed.

Theorem interp_trigger (a : A) (u : L a) :
interp (B a) (trigger A SL SB a u) = hd a u.
Proof.
unfold trigger.
etransitivity; [exact (foldA_vis (B a) (B a) (retM (B a)) a u _)|].
etransitivity; [|apply (ret_right M (B a) (hd a u))].
f_equal. apply CONT_equal. extensionality b.
change (interp (B a)
  (sgext A (fun a => B a) (ITD (B a)) a (ret_tree A SL SB (B a))
     (sg A (fun a => B a) a b)) = ret M (B a) b).
rewrite sgext_at. apply interp_ret.
Qed.

Definition bindK (D E : DCPO) (K : CONT D (M E)) : CONT (M D) (M E) :=
@Build_CONT (M D) (M E) (fun m => bind M D E m K)
  (bind_continuous_fst M D E K).

Theorem interp_bind (D E : DCPO) (f : CONT D (ITD E)) (t : ITD D) :
interp E (bindC A SL SB D E f t) =
bind M D E (interp D t) (ccomp (interp E) f).
Proof.
set (K := ccomp (interp E) f).
transitivity (foldA D E K t).
- apply (fold_fusion A SL SB D
    (ITD E) (gb A SL SB D E f) (gb_cont_k A SL SB D E f)
    (gb_cont_l A SL SB D E f)
    (M E) (ga D E K) (ga_cont_k D E K) (ga_cont_l D E K) (ga_ext D E K)
    (interp E) (interp_strict E)).
  intros l k. destruct l as ([a|] & v); cbn [gb ga].
  + exact (foldA_vis E E (retM E) a v k).
  + reflexivity.
- symmetry.
  apply (fold_fusion A SL SB D
    (M D) (ga D D (retM D)) (ga_cont_k D D (retM D))
    (ga_cont_l D D (retM D))
    (M E) (ga D E K) (ga_cont_k D E K) (ga_cont_l D E K) (ga_ext D E K)
    (bindK D E K) (Monad.Monad.bind_strict M D E K)).
  intros l k. destruct l as ([a|] & v); cbn [ga].
  + etransitivity; [apply (Monad.Monad.bind_assoc M)|].
    f_equal. now apply CONT_equal.
  + apply (ret_left M).
Qed.

(* a strict continuous function that computes as interp is interp *)
Theorem interp_unique_at (D : DCPO) (theta : CONT (ITD D) (M D)) :
theta bot = bot ->
(forall d, theta (ret_tree A SL SB D d) = ret M D d) ->
(forall a u k, theta (vis A SL SB D a u k) =
   bind M (B a) D (hd a u) (ccomp (ccomp theta k) (sgC A B a))) ->
forall t, theta t = interp D t.
Proof.
intros Hs Hret Hvis.
apply (fold_unique A SL SB D (M D) (ga D D (retM D)) (ga_cont_k D D (retM D))
  (ga_cont_l D D (retM D)) (ga_ext D D (retM D)) theta Hs).
intros t0 l Hl.
assert (Et := root_Node A SL SB D t0 l Hl).
set (KC := @Build_CONT P (ITD D) _
  (Kid_continuous A SL SB D t0)).
destruct l as ([a|] & v); cbn [ga].
- transitivity (theta (vis A SL SB D a v KC)).
  + exact (f_equal (fonc theta) Et).
  + rewrite Hvis. reflexivity.
- transitivity (theta (ret_tree A SL SB D v)).
  + exact (f_equal (fonc theta)
      (eq_trans Et (ret_tree_any A SL SB D v KC))).
  + apply Hret.
Qed.

(* freeness: interp is the only strict continuous monad morphism *)
(* that maps each trigger to the interpretation of its operation *)
Theorem interp_unique (theta : forall D : DCPO, CONT (ITD D) (M D)) :
(forall D, theta D bot = bot) ->
(forall D d, theta D (ret_tree A SL SB D d) = ret M D d) ->
(forall (D E : DCPO) (f : CONT D (ITD E)) (t : ITD D),
   theta E (bindC A SL SB D E f t) =
   bind M D E (theta D t) (ccomp (theta E) f)) ->
(forall a u, theta (B a) (trigger A SL SB a u) = hd a u) ->
forall D t, theta D t = interp D t.
Proof.
intros Hs Hret Hbind Htrig D.
apply interp_unique_at; auto.
intros a u k. rewrite (vis_trigger A SL SB D a u k).
rewrite Hbind. rewrite Htrig. f_equal. now apply CONT_equal.
Qed.

End Free.
