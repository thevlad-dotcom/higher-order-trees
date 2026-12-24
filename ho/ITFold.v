From Stdlib Require Import FunctionalExtensionality.
From HO Require Export Cases.

Unset Implicit Arguments.

(* fold on the trees over a signature, by returns and operation nodes *)
Section ITFold.

Variable F : SIG.
Variable D : DCPO.
Variable C : CPO.

Local Coercion cont_fun : CONT >-> Funclass.
Local Abbreviation PosF := (Pos (sA F) (sB F)).
Local Abbreviation LabD := (Lab (sA F) (sL F) D).
Local Abbreviation okD := (ok (sA F) (sLf F) (sBf F) D).

(* what to do at a return, and at an operation node *)
Variable f : CONT D C.
Variable g : forall a : sA F, sL F a -> CONT (sB F a) C -> C.
Hypothesis g_cont_k : forall a u,
  is_continuous (P1 := CONT_DCPO (sB F a) C) (P2 := C) (g a u).
Hypothesis g_cont_u : forall a (k : CONT (sB F a) C),
  is_continuous (P1 := sL F a) (P2 := C) (fun u => g a u k).

Definition gst (l : LabD) (k : CONT PosF C) : C :=
match l with
| existT _ o v =>
    match o return LabF (sA F) (sL F) D o -> C with
    | None => fun d => f d
    | Some a => fun u => g a u (ccomp k (sgC (sA F) (sB F) a))
    end v
end.

Lemma gst_cont_k (l : LabD) :
is_continuous (P1 := CONT_DCPO PosF C) (P2 := C) (gst l).
Proof.
destruct l as ([a|] & v); cbn [gst].
- exact (comp_is_continuous (P1 := CONT_DCPO PosF C)
    (P2 := CONT_DCPO (sB F a) C) (P3 := C)
    (g a v) (fun k => ccomp k (sgC (sA F) (sB F) a))
    (g_cont_k a v)
    (ccomp_continuous_fst (sB F a) PosF C (sgC (sA F) (sB F) a))).
- apply (cst_is_continuous (P1 := CONT_DCPO PosF C) (P2 := C)).
Qed.

Lemma gst_cont_l (k : CONT PosF C) :
is_continuous (P1 := LabD) (P2 := C) (fun l => gst l k).
Proof.
apply (sg_case_continuous (option (sA F)) (LabF (sA F) (sL F) D) C).
intros [a|]; unfold sg; cbn [gst].
- exact (g_cont_u a (ccomp k (sgC (sA F) (sB F) a))).
- exact (cont f).
Qed.

Lemma gst_ext (l : LabD) (k k' : CONT PosF C) :
(forall x, okD l x -> k x = k' x) -> gst l k = gst l k'.
Proof.
destruct l as ([a|] & v); cbn [gst]; intro H; [|reflexivity].
f_equal. apply CONT_equal. extensionality b.
exact (H (sg (sA F) (fun a => sB F a) a b) eq_refl).
Qed.

Definition itfold : CONT (itree F D) C :=
fold (sA F) (sLf F) (sBf F) D C gst gst_cont_k gst_cont_l.

Lemma itfold_bot : itfold (fbot F D) = bot.
Proof.
exact (fold_no_root (sA F) (sLf F) (sBf F) D C gst gst_cont_k gst_cont_l
  _ (Root_fbot F D)).
Qed.

Lemma itfold_pure (x : D) : itfold (pure F D x) = f x.
Proof.
exact (fold_root (sA F) (sLf F) (sBf F) D C gst gst_cont_k gst_cont_l
  (pure F D x) (lret (sA F) (sL F) D x)
  (Root_NodeC (sA F) (sLf F) (sBf F) D _ _)).
Qed.

Lemma itfold_impure (a : sA F) (u : sL F a) (k : CONT (sB F a) (itree F D)) :
itfold (impureC F D a u k) = g a u (ccomp itfold k).
Proof.
etransitivity.
{ exact (fold_root (sA F) (sLf F) (sBf F) D C gst gst_cont_k gst_cont_l
    (impureC F D a u k) (lop (sA F) (sL F) D a u)
    (Root_NodeC (sA F) (sLf F) (sBf F) D _ _)). }
cbn [gst lop sg]. f_equal. apply CONT_equal. extensionality b.
change (itfold (Kid (sA F) (sLf F) (sBf F) D (impureC F D a u k)
  (sg (sA F) (fun a => sB F a) a b)) = itfold (k b)).
now rewrite (Kid_impureC F D a u k b).
Qed.

(* the only continuous function with these equations *)
Theorem itfold_unique (h : CONT (itree F D) C) :
h (fbot F D) = bot ->
(forall x, h (pure F D x) = f x) ->
(forall a u k, h (impureC F D a u k) = g a u (ccomp h k)) ->
forall t, h t = itfold t.
Proof.
intros Hb Hp Hi.
apply (itree_eq_ind F D C (fonc h) (fonc itfold) (cont h) (cont itfold)).
- change (h (fbot F D) = itfold (fbot F D)). now rewrite Hb, itfold_bot.
- intro x. change (h (pure F D x) = itfold (pure F D x)).
  now rewrite Hp, itfold_pure.
- intros a u k Hk. change (h (impureC F D a u k) = itfold (impureC F D a u k)).
  rewrite Hi, itfold_impure. f_equal.
  apply CONT_equal. extensionality y. exact (Hk y).
Qed.

End ITFold.

(* bind is the fold that keeps operations *)
Lemma bind_is_fold (F : SIG) (D E : DCPO) (k : CONT D (itree F E)) (m : itree F D) :
fbind m k =
fonc (itfold F D (itree F E) k (fun a u k' => impureC F E a u k')
  (fun a u => impureC_continuous_k F E a u)
  (fun a k' => impureC_continuous_u F E a k')) m.
Proof.
apply (itfold_unique F D (itree F E) k (fun a u k' => impureC F E a u k')
  (fun a u => impureC_continuous_k F E a u)
  (fun a k' => impureC_continuous_u F E a k')
  (bindC (sA F) (sLf F) (sBf F) D E k)).
- apply fbind_fbot.
- intro x. apply fbind_pure.
- intros a u k'. apply fbind_impureC.
Qed.

(* the denotation is the fold that interprets each operation *)
Section DenoteFold.

Variable F : SIG.
Variable M : MONAD.
Variable hd : forall a, CONT (sL F a) (M (sB F a)).
Variable D : DCPO.

Lemma den_g_cont_k (a : sA F) (u : sL F a) :
is_continuous (P1 := CONT_DCPO (sB F a) (M D)) (P2 := M D)
  (fun k => bind M (sB F a) D (fonc (hd a) u) k).
Proof.
exact (bind_continuous_snd M (sB F a) D (fonc (hd a) u)).
Qed.

Lemma den_g_cont_u (a : sA F) (k : CONT (sB F a) (M D)) :
is_continuous (P1 := sL F a) (P2 := M D)
  (fun u => bind M (sB F a) D (fonc (hd a) u) k).
Proof.
exact (comp_is_continuous (P1 := sL F a) (P2 := M (sB F a)) (P3 := M D)
  (fun m => bind M (sB F a) D m k) (fonc (hd a))
  (bind_continuous_fst M (sB F a) D k) (cont (hd a))).
Qed.

Theorem interp_is_fold (t : itree F D) :
fonc (interp (sA F) (sLf F) (sBf F) M hd D) t =
fonc (itfold F D (M D) (retM M D)
  (fun a u k => bind M (sB F a) D (fonc (hd a) u) k)
  den_g_cont_k den_g_cont_u) t.
Proof.
apply (itfold_unique F D (M D) (retM M D)
  (fun a u k => bind M (sB F a) D (fonc (hd a) u) k)
  den_g_cont_k den_g_cont_u (interp (sA F) (sLf F) (sBf F) M hd D)).
- exact (interp_strict (sA F) (sLf F) (sBf F) M hd D).
- intro x. exact (interp_ret (sA F) (sLf F) (sBf F) M hd D x).
- intros a u k. unfold interp, impureC.
  rewrite (foldA_vis (sA F) (sLf F) (sBf F) M hd D D (retM M D) a u).
  f_equal. apply CONT_equal. extensionality y. cbn [ccomp fonc].
  unfold sgextC, sgC. cbn [fonc].
  now rewrite (sgext_at (sA F) (fun a => sB F a) (itree F D) a (fonc k) y).
Qed.

End DenoteFold.
