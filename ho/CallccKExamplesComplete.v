(* The examples of equation 2, in the complete congruence. *)
From HO Require Import CallccKGen CallccKComplete CallccKOps HOCallccK CallccKWhile.

Unset Implicit Arguments.

(* the congruence of equations 1 and 2 is included in the complete one *)
Theorem cc_cong_ccO (D : DCPO) (ansA : PADM) (A2 : Type) (GL2 GB2 : A2 -> ADM)
  tauE m1 m2 :
CallccKGen.cc_cong D ansA A2 GL2 GB2 D m1 m2 ->
ccO D ansA A2 GL2 GB2 tauE D m1 m2.
Proof.
intro H. apply (proj2 (ccO_iff_ev D ansA A2 GL2 GB2 tauE m1 m2)).
intro kappa. exact (CallccKGen.cc_cong_ev D ansA A2 GL2 GB2 tauE m1 m2 kappa H).
Qed.

(* early exit, with Writer *)
Theorem example_ccO (D : DCPO) (R : CPO) (pr : nat -> CONT R R) (d0 d1 : D) :
ccO D (const_padm R) pop pGL pGB (tauP D R pr) D
  (example D R d0 d1) (straight D R d1).
Proof.
exact (cc_cong_ccO D (const_padm R) pop pGL pGB (tauP D R pr) _ _
  (example_cong D R d0 d1)).
Qed.

(* a forever loop with a break between b1 and b2, for any other operations *)
Theorem midloop_ccO (St : Type) (ansA : PADM) (A2 : Type) (GL2 GB2 : A2 -> ADM)
  tauE t b1 b2 (x0 : St) :
ccO (discrete_DCPO St) ansA A2 GL2 GB2 tauE (discrete_DCPO St)
  (midloop St ansA A2 GL2 GB2 t b1 b2 x0)
  (seq St ansA A2 GL2 GB2 b1
     (whileP St ansA A2 GL2 GB2 t (seq St ansA A2 GL2 GB2 b2 b1)) x0).
Proof.
exact (cc_cong_ccO _ ansA A2 GL2 GB2 tauE _ _
  (midloop_cong St ansA A2 GL2 GB2 t b1 b2 x0)).
Qed.

(* a forever loop with the break at the start, for any other operations *)
Theorem brkloop_ccO (St : Type) (ansA : PADM) (A2 : Type) (GL2 GB2 : A2 -> ADM)
  tauE c b (x0 : St) :
ccO (discrete_DCPO St) ansA A2 GL2 GB2 tauE (discrete_DCPO St)
  (brkloop St ansA A2 GL2 GB2 c b x0) (whileC St ansA A2 GL2 GB2 c b x0).
Proof.
exact (cc_cong_ccO _ ansA A2 GL2 GB2 tauE _ _
  (brkloop_cong St ansA A2 GL2 GB2 c b x0)).
Qed.
