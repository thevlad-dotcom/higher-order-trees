(* Congruent trees have the same weakest preconditions, with conditional equations. *)
From Stdlib Require Import FunctionalExtensionality.
From Logic Require Import LiberalTruth Truth.
From HO Require Import DITWp CondEq CallccKCond CallccKWhile.

Unset Implicit Arguments.

(* weakest preconditions given by generic effects *)
Section WpCond.

Variable V : CPO.
Variable St : DCPO.
Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).
Variable op : forall a, CONT (L a) (DSN V St (B a)).

Local Abbreviation Sg := {| sA := A; sLf := SL; sBf := SB |}.
Local Abbreviation TM := (Compat.itree_monad Sg).
Local Abbreviation theta := (dobsm V St A SL SB op).

(* conditional equations satisfied by the interpretation *)
Variable CE : CEQ TM -> Prop.

Hypothesis CE_sound : forall c, CE c ->
(forall i, theta (ceP TM c i) (cePl TM c i) = theta (ceP TM c i) (cePr TM c i)) ->
theta (ceC TM c) (ceCl TM c) = theta (ceC TM c) (ceCr TM c).

Theorem dowp_condcong (D : DCPO) (m1 m2 : Compat.itree Sg D)
(Q : CONT (DSt St D) V) (s : St) :
condcong TM CE D m1 m2 ->
dowp V St A SL SB op D m1 Q s = dowp V St A SL SB op D m2 Q s.
Proof.
intro H. unfold dowp, dobs.
now rewrite (condcong_sound TM CE _ theta CE_sound D m1 m2 H).
Qed.

End WpCond.

(* call/cc: congruent trees satisfy the same triples, liberal and total *)
Section CallccTriples.

Variable St : Type.
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation ND := (discrete_DCPO St).

Theorem choare_cccong
(tauE : forall a : A2, CONT (GSL (ccop + A2)
  (GL12 ccop A2 (ccGL ND (const_padm liberal_truth_CPO)) GL2)
  (T12 ccop A2 (ccGL ND (const_padm liberal_truth_CPO)) (ccGB ND) GL2 GB2 ND)
  (inr a))
  (CallccKGen.NR ND (const_padm liberal_truth_CPO) A2 GL2 GB2
    (GSB (ccop + A2) (GB12 ccop A2 (ccGB ND) GB2)
      (T12 ccop A2 (ccGL ND (const_padm liberal_truth_CPO)) (ccGB ND)
         GL2 GB2 ND) (inr a))))
P f f' Q :
(forall x, cccong ND (const_padm liberal_truth_CPO) A2 GL2 GB2 tauE ND
   (f x) (f' x)) ->
(choare St A2 GL2 GB2 tauE P f Q <-> choare St A2 GL2 GB2 tauE P f' Q).
Proof.
intro H. unfold choare, cwp.
assert (E : forall x, CallccKGen.ev ND (const_padm liberal_truth_CPO) A2 GL2 GB2
  tauE (f x) (post St Q) = CallccKGen.ev ND (const_padm liberal_truth_CPO) A2
  GL2 GB2 tauE (f' x) (post St Q)).
{ intro x. exact (proj1 (cccong_iff_ev _ _ _ _ _ tauE (f x) (f' x)) (H x) _). }
split; intros Hh x Hx; [rewrite <- E | rewrite E]; now apply Hh.
Qed.

Theorem choare_tot_cccong
(tauE : forall a : A2, CONT (GSL (ccop + A2)
  (GL12 ccop A2 (ccGL ND (const_padm truth_CPO)) GL2)
  (T12 ccop A2 (ccGL ND (const_padm truth_CPO)) (ccGB ND) GL2 GB2 ND)
  (inr a))
  (CallccKGen.NR ND (const_padm truth_CPO) A2 GL2 GB2
    (GSB (ccop + A2) (GB12 ccop A2 (ccGB ND) GB2)
      (T12 ccop A2 (ccGL ND (const_padm truth_CPO)) (ccGB ND)
         GL2 GB2 ND) (inr a))))
P f f' Q :
(forall x, cccong ND (const_padm truth_CPO) A2 GL2 GB2 tauE ND (f x) (f' x)) ->
(choare_tot St A2 GL2 GB2 tauE P f Q <-> choare_tot St A2 GL2 GB2 tauE P f' Q).
Proof.
intro H. unfold choare_tot, cwp_tot.
assert (E : forall x, CallccKGen.ev ND (const_padm truth_CPO) A2 GL2 GB2
  tauE (f x) (post_tot St Q) = CallccKGen.ev ND (const_padm truth_CPO) A2
  GL2 GB2 tauE (f' x) (post_tot St Q)).
{ intro x. exact (proj1 (cccong_iff_ev _ _ _ _ _ tauE (f x) (f' x)) (H x) _). }
split; intros Hh x Hx; [rewrite <- E | rewrite E]; now apply Hh.
Qed.

End CallccTriples.
