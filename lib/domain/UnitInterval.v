From Stdlib Require Import Reals Lra.
From Domain Require Export ENNReal Below ProdCont.

Unset Implicit Arguments.
Local Open Scope R_scope.

(* a probability: a real number between 0 and 1 *)
Record Pr : Type := mkPr { pval : R; pval_range : 0 <= pval <= 1 }.

Lemma half_range : 0 <= 1 / 2 <= 1.
Proof. lra. Qed.

Definition half : Pr := mkPr (1 / 2) half_range.

(* the unit interval: the costs below 1 *)
Definition UI : CPO := Below_CPO ENNReal_CPO er_one.

Definition ui_one : UI := mkB ENNReal_CPO er_one er_one (er_le_refl er_one).

Lemma er_mix_one (p : R) (Hp : 0 <= p <= 1) :
@er_mix p Hp er_one er_one = er_one.
Proof.
unfold er_one. rewrite er_mix_of_R. apply er_of_R_eq. lra.
Qed.

Lemma ui_mix_le (p : Pr) (x y : UI) :
er_le (@er_mix (pval p) (pval_range p)
  (bval ENNReal_CPO er_one x) (bval ENNReal_CPO er_one y)) er_one.
Proof.
apply (er_le_trans _ (@er_mix (pval p) (pval_range p) er_one er_one)).
- apply er_mix_mono; apply (bval_le ENNReal_CPO er_one).
- rewrite er_mix_one. apply er_le_refl.
Qed.

(* the mix of two elements, with probability p for the first *)
Definition ui_mix (p : Pr) (x y : UI) : UI :=
mkB ENNReal_CPO er_one _ (ui_mix_le p x y).

Lemma ui_mix_cont (p : Pr) :
is_continuous (P1 := PROD_DCPO UI UI) (P2 := UI)
  (fun xy => ui_mix p (fst xy) (snd xy)).
Proof.
apply (to_below_continuous ENNReal_CPO er_one (PROD_DCPO UI UI)).
exact (comp_is_continuous (P1 := PROD_DCPO UI UI)
  (P2 := PROD_DCPO ENNReal_DCPO ENNReal_DCPO) (P3 := ENNReal_DCPO)
  (fun xy => @er_mix (pval p) (pval_range p) (fst xy) (snd xy))
  (fun xy : UI * UI => (bval ENNReal_CPO er_one (fst xy),
                         bval ENNReal_CPO er_one (snd xy)))
  (@er_mix_cont_pair (pval p) (pval_range p))
  (pairing_is_continuous (PROD_DCPO UI UI) ENNReal_DCPO ENNReal_DCPO _ _
     (comp_is_continuous (P1 := PROD_DCPO UI UI) (P2 := UI) (P3 := ENNReal_DCPO)
        (bval ENNReal_CPO er_one) fst (bval_continuous ENNReal_CPO er_one)
        (fst_is_continuous UI UI))
     (comp_is_continuous (P1 := PROD_DCPO UI UI) (P2 := UI) (P3 := ENNReal_DCPO)
        (bval ENNReal_CPO er_one) snd (bval_continuous ENNReal_CPO er_one)
        (snd_is_continuous UI UI)))).
Qed.

(* the mix of two costs *)
Definition er_mixP (p : Pr) (x y : ENNReal_CPO) : ENNReal_CPO :=
@er_mix (pval p) (pval_range p) x y.

Lemma er_mixP_cont (p : Pr) :
is_continuous (P1 := PROD_DCPO ENNReal_CPO ENNReal_CPO) (P2 := ENNReal_CPO)
  (fun xy => er_mixP p (fst xy) (snd xy)).
Proof.
exact (@er_mix_cont_pair (pval p) (pval_range p)).
Qed.
