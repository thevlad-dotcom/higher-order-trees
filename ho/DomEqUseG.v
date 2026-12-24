From HO Require Export Compat DITWp ITCoprod ITCong Sets.

Unset Implicit Arguments.

(* a signature given by domain functors of one unknown: the stored trees *)
Section DomEqAdm.

Variable A : Type.
Variables GL GB : A -> ADM.
Variable D : DCPO.

(* the arguments and the responses, at a CPO *)
Definition GSL (X : CPO) (a : A) : DCPO := ob (GL a) X.
Definition GSB (X : CPO) (a : A) : DCPO := ob (GB a) X.

(* the functors, applied to the trees with values in D *)
Definition GFL (a : A) : SADM DCPO := sat DCPO D (GL a).
Definition GFB (a : A) : SADM DCPO := sat DCPO D (GB a).

(* the trees with values in D: they are the stored trees *)
Definition GT : CPO := IT A GFL GFB D.

End DomEqAdm.

(* the constructions on trees, for such a signature *)
Section DomEqUseG.

Variable A : Type.
Variables GL GB : A -> ADM.
Variable D : DCPO.

Local Abbreviation TT := (GT A GL GB D).
Local Abbreviation LT := (GSL A GL TT).
Local Abbreviation BT := (GSB A GB TT).
Local Abbreviation FL := (GFL A GL D).
Local Abbreviation FB := (GFB A GB D).

(* the signature *)
Definition GSigT : SIG := {| sA := A; sLf := FL; sBf := FB |}.

(* the monad of trees over this signature, for every value domain *)
Definition G_monad : MONAD := Compat.itree_monad GSigT.

(* fold and the free monad property *)
Definition G_fold := fold A FL FB D.
Definition G_fold_unique := fold_unique A FL FB D.
Definition G_interp := interp A FL FB.
Definition G_free := ITM_free A FL FB.

(* trees over these arguments and responses, fixed, and another effect *)
Definition G_coproduct (A2 : Type) (L2 B2 : A2 -> DCPO) :=
eff_coproduct A A2 LT BT L2 B2.

(* equivalent programs have the same interpretation *)
Definition G_cong := it_cong A FL FB.
Definition G_cong_sound := it_cong_sound A FL FB.

(* weakest preconditions with states in a domain, and their rules *)
Definition G_dowp (V : CPO) (St : DCPO) :=
dowp V St A FL FB.
Definition G_dowp_bot (V : CPO)
(St : DCPO) := dowp_bot V St A FL FB.
Definition G_dowp_ret (V : CPO)
(St : DCPO) := dowp_ret V St A FL FB.
Definition G_dowp_trigger (V : CPO)
(St : DCPO) := dowp_trigger V St A FL FB.
Definition G_dowp_bind (V : CPO)
(St : DCPO) := dowp_bind V St A FL FB.
Definition G_dowp_vis (V : CPO)
(St : DCPO) := dowp_vis V St A FL FB.
Definition G_dowp_monotone (V : CPO)
(St : DCPO) := dowp_monotone V St A FL FB.
Definition G_dowp_continuous (V : CPO)
(St : DCPO) := dowp_continuous V St A FL FB.
Definition G_dowp_cong (V : CPO)
(St : DCPO) := dowp_cong V St A FL FB.

(* programs can be least fixed points in the solution *)
Lemma GT_fix_eq (f : TT -> TT) :
is_continuous (P1 := TT) (P2 := TT) f ->
ffix (X := TT) f = f (ffix (X := TT) f).
Proof.
intro Hc. symmetry. exact (ffix_fixpoint_eq (X := TT) f Hc).
Qed.

End DomEqUseG.
