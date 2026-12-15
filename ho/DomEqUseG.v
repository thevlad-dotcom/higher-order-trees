From HO Require Export TreeAlpha Compat DITWp ITCoprod ITCong Sets.

Unset Implicit Arguments.

(* the trees are unfolded here, to see them as the solution *)
Local Transparent IT.

(* the solution over admissible constructions, and its isomorphism *)
Section DomEqAdm.

Variable A : Type.
Variables GL GB : A -> ADM.
Variable D : DCPO.

Definition GSL (X : CPO) (a : A) : DCPO := ob (GL a) X.
Definition GSB (X : CPO) (a : A) : DCPO := ob (GB a) X.

(* the solution *)
Definition GT : CPO := TS A GL GB D.

(* the trees over the signature built on the solution, to it and back *)
Definition gfoldTC : CONT (IT A (GSL GT) (GSB GT) D) GT :=
alpha A GL GB D.
Definition gunfoldTC : CONT GT (IT A (GSL GT) (GSB GT) D) :=
alpha_inv A GL GB D.

Definition gfold_T (s : IT A (GSL GT) (GSB GT) D) : GT := fonc gfoldTC s.
Definition gunfold_T (t : GT) : IT A (GSL GT) (GSB GT) D := fonc gunfoldTC t.

Theorem gfold_unfold_T (t : GT) : gfold_T (gunfold_T t) = t.
Proof.
exact (alpha_alpha_inv A GL GB D t).
Qed.

Theorem gunfold_fold_T (s : IT A (GSL GT) (GSB GT) D) :
gunfold_T (gfold_T s) = s.
Proof.
exact (alpha_inv_alpha A GL GB D s).
Qed.

End DomEqAdm.

(* the constructions on trees, at the solution over admissible constructions *)
Section DomEqUseG.

Variable A : Type.
Variables GL GB : A -> ADM.
Variable D : DCPO.

Local Abbreviation TT := (GT A GL GB D).
Local Abbreviation LT := (GSL A GL TT).
Local Abbreviation BT := (GSB A GB TT).

(* the signature built on the solution *)
Definition GSigT : SIG := {| sA := A; sL := LT; sB := BT |}.

(* the solution, as trees over this signature, and back *)
Definition gas_tree (t : TT) : Compat.itree GSigT D := gunfold_T A GL GB D t.
Definition gof_tree (m : Compat.itree GSigT D) : TT := gfold_T A GL GB D m.

Lemma gof_as_tree (t : TT) : gof_tree (gas_tree t) = t.
Proof.
exact (gfold_unfold_T A GL GB D t).
Qed.

Lemma gas_of_tree (m : Compat.itree GSigT D) : gas_tree (gof_tree m) = m.
Proof.
exact (gunfold_fold_T A GL GB D m).
Qed.

(* the monad of trees over this signature, for every value domain *)
Definition G_monad : MONAD := Compat.itree_monad GSigT.

(* fold and the free monad property *)
Definition G_fold :=
fold A LT BT D.
Definition G_fold_unique :=
fold_unique A LT BT D.
Definition G_interp := interp A LT BT.
Definition G_free := ITM_free A LT BT.

(* a fold on the solution itself goes through the isomorphism *)
Definition gfold_on_T (Y : CPO) (g : Lab A LT D -> CONT (Pos A BT) Y -> Y)
(gk : forall l, is_continuous (P1 := CONT_DCPO (Pos A BT) Y) (P2 := Y) (g l))
(gl : forall k, is_continuous (P1 := Lab A LT D) (P2 := Y)
  (fun l => g l k)) : CONT TT Y :=
ccomp (G_fold Y g gk gl) (gunfoldTC A GL GB D).

(* the coproduct with the trees over any other signature *)
Definition G_coproduct (A2 : Type) (L2 B2 : A2 -> DCPO) :=
it_coproduct LT BT L2 B2.

(* equivalent programs have the same interpretation *)
Definition G_cong := it_cong A LT BT.
Definition G_cong_sound := it_cong_sound A LT BT.

(* weakest preconditions with states in a domain, and their rules *)
Definition G_dowp (V : CPO) (St : DCPO) :=
dowp V St A LT BT.
Definition G_dowp_bot (V : CPO)
(St : DCPO) := dowp_bot V St A LT BT.
Definition G_dowp_ret (V : CPO)
(St : DCPO) := dowp_ret V St A LT BT.
Definition G_dowp_trigger (V : CPO)
(St : DCPO) := dowp_trigger V St A LT BT.
Definition G_dowp_bind (V : CPO)
(St : DCPO) := dowp_bind V St A LT BT.
Definition G_dowp_vis (V : CPO)
(St : DCPO) := dowp_vis V St A LT BT.
Definition G_dowp_monotone (V : CPO)
(St : DCPO) := dowp_monotone V St A LT BT.
Definition G_dowp_continuous (V : CPO)
(St : DCPO) := dowp_continuous V St A LT BT.
Definition G_dowp_cong (V : CPO)
(St : DCPO) := dowp_cong V St A LT BT.

(* programs can be least fixed points in the solution *)
Lemma GT_fix_eq (f : TT -> TT) :
is_continuous (P1 := TT) (P2 := TT) f ->
ffix (X := TT) f = f (ffix (X := TT) f).
Proof.
intro Hc. symmetry. exact (ffix_fixpoint_eq (X := TT) f Hc).
Qed.

End DomEqUseG.
