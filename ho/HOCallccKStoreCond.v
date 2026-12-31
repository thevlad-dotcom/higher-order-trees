(* The loop with a stored escape function: its congruences, by completeness. *)
From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Import CondEq CallccKCond HOCallccKStore.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

Section LoopCond.

Local Abbreviation N := (discrete_DCPO nat).
Local Abbreviation A2 := (sname + pop)%type.
Local Abbreviation GL2 := (GL12 sname pop (sGL N) pGL).
Local Abbreviation GB2 := (GB12 sname pop (sGB N) pGB).
Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL N (ansA N)) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB N) GB2).
Local Abbreviation TP :=
  (T12 ccop A2 (ccGL N (ansA N)) (ccGB N) GL2 GB2 N).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB N).
Local Abbreviation PR := (Compat.itree ST N).
Local Abbreviation ED := (CONT_DCPO N TT).
Local Abbreviation R := (pob (ansA N) TP).
Local Abbreviation cc := (cccong N (ansA N) A2 GL2 GB2 (tauSO N)).
Local Abbreviation evs := (HOCallccKStore.evs N).

Variable n : nat.

(* completeness, at this signature *)
Lemma cc_of_evs (m1 m2 : PR) :
(forall (kappa : CONT N R) (s : ED), evs m1 kappa s = evs m2 kappa s) ->
cc N m1 m2.
Proof.
intro H. apply (proj2 (cccong_iff_ev N (ansA N) A2 GL2 GB2 (tauSO N) m1 m2)).
intro kappa. apply CONT_equal. extensionality s. exact (H kappa s).
Qed.

(* congruence under writes *)
Lemma cc_write (x : nat) (m1 m2 : PR) :
cc N m1 m2 -> cc N (writeK N x m1) (writeK N x m2).
Proof.
intro H. unfold HOCallccKStore.writeK.
rewrite !(CallccKGen.impureC_trig N (ansA N) A2 GL2 GB2 N (inr (inr CWrite))).
apply condcong_bind; [apply condcong_refl | intro u; exact H].
Qed.

Lemma cc_pks (k x : nat) (m1 m2 : PR) :
cc N m1 m2 -> cc N (pks k x m1) (pks k x m2).
Proof.
revert x. induction k as [|k IH]; intros x H; cbn [pks].
- exact H.
- apply cc_write. exact (IH (S x) H).
Qed.

(* one round: write x, then re-enter with x + 1 *)
Lemma evs_loopB_step (x : nat) (kappa : CONT N R) (s : ED) :
x < n -> evs (loopB n x) kappa s = evs (writeK N x (loopB n (S x))) kappa s.
Proof.
intro Hx. unfold loopB. rewrite evs_putB, evs_write, evs_putB.
change (evs (lk n x) kappa (ccomp (thrC N) (evk N (lkC n) kappa)) =
  write N x (evs (lk n (S x)) kappa (ccomp (thrC N) (evk N (lkC n) kappa)))).
unfold lk at 1. rewrite evs_write. apply Nat.ltb_lt in Hx. rewrite Hx. f_equal.
apply (evs_get_esc N (lkC n) (S x) (resume x) (fret ST N) kappa).
intro e. symmetry. exact (@fbind_fret_right ST N _).
Qed.

(* from x, the rounds up to n *)
Lemma evs_loopB_rounds (k x : nat) (kappa : CONT N R) (s : ED) :
x + k = n -> evs (loopB n x) kappa s = evs (pks k x (loopB n n)) kappa s.
Proof.
revert x s. induction k as [|k IH]; intros x s Hx.
- rewrite Nat.add_0_r in Hx. subst x. reflexivity.
- cbn [pks]. rewrite (evs_loopB_step x) by lia. rewrite !evs_write.
  f_equal. apply IH. lia.
Qed.

(* n rounds; the final store still holds the escape function *)
Theorem loop_cong : cc N (loop_prog n) (pks n 0 (loopB n n)).
Proof.
rewrite loop_prog_B. apply cc_of_evs. intros kappa s.
apply evs_loopB_rounds. reflexivity.
Qed.

(* the last round, followed by a put of f *)
Lemma last_forget (f : ED) :
cc N (fbind (loopB n n) (putRet N f)) (writeK N n (putK N f (pure ST N n))).
Proof.
apply cc_of_evs. intros kappa s.
unfold loopB, callccK.
rewrite CallccKGen.callccK_ccT, fbind_assoc, <- CallccKGen.callccK_ccT.
change (evs (callccK N (putB N n) (kcomp N (lkC n) (putRet N f))) kappa s =
  evs (writeK N n (putK N f (pure ST N n))) kappa s).
rewrite evs_putB, lk_putRet, !evs_write.
unfold putK. rewrite !evs_put_node. reflexivity.
Qed.

(* then storing f forgets the escape function *)
Theorem loop_forget_cong (f : ED) :
cc N (fbind (loop_prog n) (putRet N f))
  (pks n 0 (writeK N n (putK N f (pure ST N n)))).
Proof.
apply condcong_trans with (m2 := fbind (pks n 0 (loopB n n)) (putRet N f)).
- apply condcong_bind; [exact loop_cong | intro y; apply condcong_refl].
- rewrite fbind_pks. apply cc_pks. apply last_forget.
Qed.

End LoopCond.
