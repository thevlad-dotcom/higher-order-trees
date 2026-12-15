(* The early exit and the loop with a break, in the congruence of call/cc. *)
From HO Require Import CallccKCond HOCallccK CallccKWhile.

Unset Implicit Arguments.

(* the early exit *)
Theorem exit_cccong (D : DCPO) (R : CPO) (pr : nat -> CONT R R) (d0 d1 : D) :
cccong D (const_padm R) pop pGL pGB (tauP D R pr) D
  (example D R d0 d1) (straight D R d1).
Proof.
apply cc_cong_cccong. exact (example_cong D R d0 d1).
Qed.

(* the forever loop with a break between b1 and b2 *)
Theorem midloop_cccong (St : Type) (ansA : PADM) (A2 : Type)
(GL2 GB2 : A2 -> ADM)
(tauE : forall a : A2, CONT (GSL (ccop + A2)
  (GL12 ccop A2 (ccGL (discrete_DCPO St) ansA) GL2)
  (T12 ccop A2 (ccGL (discrete_DCPO St) ansA) (ccGB (discrete_DCPO St))
     GL2 GB2 (discrete_DCPO St)) (inr a))
  (CallccKGen.NR (discrete_DCPO St) ansA A2 GL2 GB2
    (GSB (ccop + A2) (GB12 ccop A2 (ccGB (discrete_DCPO St)) GB2)
      (T12 ccop A2 (ccGL (discrete_DCPO St) ansA) (ccGB (discrete_DCPO St))
         GL2 GB2 (discrete_DCPO St)) (inr a))))
t b1 b2 (x0 : St) :
cccong (discrete_DCPO St) ansA A2 GL2 GB2 tauE (discrete_DCPO St)
  (midloop St ansA A2 GL2 GB2 t b1 b2 x0)
  (seq St ansA A2 GL2 GB2 b1
     (whileP St ansA A2 GL2 GB2 t (seq St ansA A2 GL2 GB2 b2 b1)) x0).
Proof.
apply cc_cong_cccong. apply midloop_cong.
Qed.
