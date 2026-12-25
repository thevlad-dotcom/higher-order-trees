From Stdlib Require Import FunctionalExtensionality Arith Lia Reals Lra.
From Domain Require Export UnitInterval.
From Logic Require Import Truth.
From HO Require Export DITWhile ObsChange Prob StateK CallccKWhile.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.
Local Abbreviation B2 := HO.TreeLib.B2.
Local Abbreviation TV := truth_CPO.
Local Abbreviation NatD := (discrete_DCPO nat).

(* the states are the values of a counter *)
Local Abbreviation SE := (const_adm NatD).
Local Abbreviation F0 := (state_sig SE UP).
Local Abbreviation DS := (DSt NatD).

(* a function of a value from a set and of the counter, as a postcondition *)
Definition dQ (V : CPO) (I : Type) (f : I -> nat -> V) :
CONT (DS (discrete_DCPO I)) V :=
dpair V NatD I (fun i => @Build_CONT NatD V (f i) (from_discrete_cont (f i))).

Lemma dQ_const (V : CPO) (I : Type) (c : V) (p : DS (discrete_DCPO I)) :
fonc (dQ V I (fun _ _ => c)) p <= c.
Proof. destruct p. apply refl. Qed.

(* the task: a loop over State that counts the counter down to 0 *)
Section Task.

Definition posK : CONT NatD (itree F0 B2) :=
@Build_CONT NatD (itree F0 B2) (fun i : nat => pure F0 B2 (0 <? i))
  (from_discrete_cont _).

Definition decK : CONT NatD (itree F0 U) :=
@Build_CONT NatD (itree F0 U) (fun i : nat => @fput SE UP (i - 1))
  (from_discrete_cont _).

(* is the counter positive *)
Definition tst (_ : unit) : itree F0 B2 := fbind (@fget SE UP) posK.

(* decrement the counter *)
Definition dec (_ : unit) : itree F0 U := fbind (@fget SE UP) decK.

Definition countdown : itree F0 U := whileV F0 unit tst dec tt.

(* set the counter to n, then count down *)
Definition task (n : nat) : itree F0 U :=
fbind (@fput SE UP n) (cstC U (itree F0 U) countdown).

(* weakest preconditions of the parts, for all observations *)
Section TaskWp.

Variable V : CPO.

Local Abbreviation wp := (swp V SE UP).
Local Abbreviation op := (sdop V SE UP).

Lemma wp_tst (x : unit) (R : CONT (DS B2) V) (s : nat) :
wp B2 (tst x) R s = fonc R (0 <? s, s).
Proof.
unfold tst. rewrite swp_fbind, swp_fget.
exact (swp_pure V SE UP B2 (0 <? s) R s).
Qed.

Lemma wp_dec (x : unit) (Q : CONT (DS U) V) (s : nat) :
wp U (dec x) Q s = fonc Q (tt, s - 1).
Proof.
unfold dec. rewrite swp_fbind, swp_fget.
exact (swp_fput V SE UP (s - 1) Q s).
Qed.

Lemma wp_task (n : nat) (Q : CONT (DS U) V) (s : nat) :
wp U (task n) Q s = wp U countdown Q n.
Proof.
unfold task. rewrite swp_fbind.
exact (swp_fput V SE UP n _ s).
Qed.

(* upper bound: a postcondition below c gives at most c *)
Theorem task_upper (n : nat) (c : V) (Q : CONT (DS U) V) (s : nat) :
(forall p, fonc Q p <= c) -> wp U (task n) Q s <= c.
Proof.
intro HQ. rewrite wp_task.
refine (whileV_upper F0 unit V NatD op tst dec Q (dQ V unit (fun _ _ => c))
  _ tt n).
intros x s'.
change (wp B2 (tst x)
  (DITWhile.bpost F0 unit V NatD op dec x (dQ V unit (fun _ _ => c)) Q) s'
  <= c).
rewrite wp_tst. destruct (0 <? s').
- rewrite bpost_true.
  change (wp U (dec x) (dQ V unit (fun _ _ => c)) s' <= c).
  rewrite wp_dec. apply refl.
- rewrite bpost_false. apply HQ.
Qed.

End TaskWp.

(* the counter is 0 *)
Definition at0 : CONT (DS U) TV := dQ TV unit (fun _ s => s = 0).

(* with truth values: the task terminates, with the counter at 0 *)
Theorem task_total (n s : nat) : swp TV SE UP U (task n) at0 s.
Proof.
rewrite wp_task.
refine (thoare_whileV F0 unit NatD (sdop TV SE UP) tst dec
  (dQ TV unit (fun _ _ => True))
  (fun _ => dQ TV bool (fun v s => if v then 0 < s else s = 0)) at0
  (@Build_CONT (DS U) NatD snd (snd_is_continuous U NatD))
  _ _ _ tt n Logic.I).
- intros x k s' [_ Hk].
  change (swp TV SE UP B2 (tst x)
    (gpost (DS B2) (dQ TV bool (fun v s => if v then 0 < s else s = 0))
      (atx unit NatD (@Build_CONT (DS U) NatD snd (snd_is_continuous U NatD))
        x) (fun j => (j <= k)%nat)) s').
  rewrite wp_tst. split.
  + change (if 0 <? s' then 0 < s' else s' = 0).
    destruct (Nat.ltb_spec 0 s'); lia.
  + change ((s' <= k)%nat). change (s' = k) in Hk. lia.
- intros x k s' [H Hk].
  change (0 < s') in H. change (s' = k) in Hk.
  change (swp TV SE UP U (dec x)
    (gpost (DS U) (dQ TV unit (fun _ _ => True))
      (@Build_CONT (DS U) NatD snd (snd_is_continuous U NatD))
      (fun j => j < k)) s').
  rewrite wp_dec. split; [exact Logic.I|].
  change (s' - 1 < k). lia.
- intros x s' H. exact H.
Qed.

(* by the change of observations: lower bound, for all observations *)
Theorem task_lower (V : CPO) (n : nat) (c : V) (Q : CONT (DS U) V) (s : nat) :
c <= fonc Q (tt, 0) -> c <= swp V SE UP U (task n) Q s.
Proof.
intro HQ.
refine (swp_of_truth_lower V c SE UP U (task n) at0 Q s (task_total n s) _).
intros [[] s'] E. change (s' = 0) in E. rewrite E. exact HQ.
Qed.

End Task.

(* State and the coin, as the other effect of call/cc *)
Definition rGL (a : sname + unit) : ADM :=
match a with inl a => stGL SE a | inr _ => const_adm (discrete_DCPO Pr) end.

Definition rGB (a : sname + unit) : ADM :=
match a with inl a => stGB SE a | inr _ => const_adm B2 end.

(* call/cc with State and the coin: the logic with the counter as state *)
Section Retry.

Variable V : CPO.
Variable mix : Pr -> V -> V -> V.
Hypothesis mix_cont : forall p : Pr,
  is_continuous (P1 := PROD_DCPO V V) (P2 := V)
    (fun xy => mix p (fst xy) (snd xy)).

Local Abbreviation A2 := (sname + unit)%type.
Local Abbreviation RK := (CONT_CPO NatD V).
Local Abbreviation ansK := (const_padm RK).
Local Abbreviation ND := (discrete_DCPO unit).
Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL ND ansK) rGL).
Local Abbreviation GB := (GB12 ccop A2 (ccGB ND) rGB).
Local Abbreviation TP := (T12 ccop A2 (ccGL ND ansK) (ccGB ND) rGL rGB ND).
Local Abbreviation ST := (GSigT SA GL GB ND).
Local Abbreviation PR := (Compat.itree ST ND).
Local Abbreviation LT := (GSL SA GL TP).
Local Abbreviation BT := (GSB SA GB TP).
Local Abbreviation FLT := (GFL SA GL ND).
Local Abbreviation FBT := (GFB SA GB ND).
Local Abbreviation SM := (DSN V NatD).
Local Abbreviation NRK := (CallccKGen.NR ND ansK A2 rGL rGB).

(* the predicate transformers of State and of the coin *)
Definition op2 (a : A2) : CONT (LT (inr a)) (SM (BT (inr a))) :=
match a as a' return CONT (LT (inr a')) (SM (BT (inr a'))) with
| inl Get => sdop V SE UP Get
| inl Put => sdop V SE UP Put
| inr u => choose_op V mix mix_cont NatD u
end.

(* their interpretation in the continuation monad *)
Definition tauK (a : A2) : CONT (LT (inr a)) (NRK (BT (inr a))) :=
ccomp (fromSC V NatD (BT (inr a))) (op2 a).

Local Abbreviation evM := (CallccKGen.evM ND ansK A2 rGL rGB tauK).
Local Abbreviation ev := (CallccKGen.ev ND ansK A2 rGL rGB tauK).

(* the predicate transformers of all the operations *)
Definition kop : forall a : SA, CONT (LT a) (SM (BT a)) :=
StateK.opS V NatD SA FLT FBT evM.

(* weakest preconditions *)
Definition kwp (E : DCPO) (m : Compat.itree ST E) (Q : CONT (DS E) V)
(s : nat) : V :=
dowp V NatD SA FLT FBT kop E m Q s.

(* they are the denotations *)
Lemma kwp_ev (m : PR) (Q : CONT (DS ND) V) (s : nat) :
kwp ND m Q s = fonc (ev m (curQ V NatD ND Q)) s.
Proof.
unfold kwp, kop. rewrite (dowp_S V NatD SA FLT FBT evM ND m Q s).
rewrite <- (CallccKGen.evM_ev_at ND ansK A2 rGL rGB tauK m (curQ V NatD ND Q)).
reflexivity.
Qed.

(* on State and the coin, they are the given predicate transformers *)
Lemma kop_E (a : A2) (u : LT (inr a)) : fonc (kop (inr a)) u = fonc (op2 a) u.
Proof.
change (toS V NatD (BT (inr a))
  (evM (BT (inr a)) (trigger SA FLT FBT (inr a) u)) = fonc (op2 a) u).
rewrite (CallccKGen.evM_E ND ansK A2 rGL rGB tauK a u).
exact (toS_fromS V NatD (BT (inr a)) (fonc (op2 a) u)).
Qed.

(* the State operations, as operations of the whole signature *)
Definition inj_hd (a : sname) : CONT (sL F0 a) (Compat.itree ST (sB F0 a)) :=
match a as a' return CONT (sL F0 a') (Compat.itree ST (sB F0 a')) with
| Get => @Build_CONT _ _ (trigger SA FLT FBT (inr (inl Get)))
    (@trigger_continuous SA FLT FBT (inr (inl Get)))
| Put => @Build_CONT _ _ (trigger SA FLT FBT (inr (inl Put)))
    (@trigger_continuous SA FLT FBT (inr (inl Put)))
end.

(* a tree over State, as a tree over the whole signature *)
Definition inj : MONAD_MORPHISM (Compat.itree_monad F0) (Compat.itree_monad ST) :=
interp_mor sname (sLf F0) (sBf F0) (Compat.itree_monad ST) inj_hd.

(* its weakest precondition is the one of the logic of State *)
Theorem kwp_inj (E : DCPO) (m : itree F0 E) (Q : CONT (DS E) V) (s : nat) :
kwp E (inj E m) Q s = swp V SE UP E m Q s.
Proof.
assert (H : dobs V NatD SA FLT FBT kop E (inj E m) =
  dobs V NatD sname (sLf F0) (sBf F0) (sdop V SE UP) E m).
{ refine (ITM_free sname (sLf F0) (sBf F0) SM (sdop V SE UP)
    (mmor_comp (dobsm V NatD SA FLT FBT kop) inj) _ E m).
  intros a u.
  change (dobs V NatD SA FLT FBT kop (sB F0 a)
    (inj (sB F0 a) (trigger sname (sLf F0) (sBf F0) a u)) =
    fonc (sdop V SE UP a) u).
  unfold inj. rewrite interp_mor_trigger.
  destruct a.
  - change (dobs V NatD SA FLT FBT kop (BT (inr (inl Get)))
      (trigger SA FLT FBT (inr (inl Get)) u) = fonc (sdop V SE UP Get) u).
    exact (eq_trans (dobs_trigger V NatD SA FLT FBT kop (inr (inl Get)) u)
      (kop_E (inl Get) u)).
  - change (dobs V NatD SA FLT FBT kop (BT (inr (inl Put)))
      (trigger SA FLT FBT (inr (inl Put)) u) = fonc (sdop V SE UP Put) u).
    exact (eq_trans (dobs_trigger V NatD SA FLT FBT kop (inr (inl Put)) u)
      (kop_E (inl Put) u)). }
unfold kwp, swp, dowp. rewrite H. reflexivity.
Qed.

(* the fair coin *)
Definition flipT : Compat.itree ST B2 := trigger SA FLT FBT (inr (inr tt)) half.

Lemma kwp_flip (R : CONT (DS B2) V) (s : nat) :
kwp B2 flipT R s = mix half (fonc R (true, s)) (fonc R (false, s)).
Proof.
unfold kwp, flipT.
etransitivity;
  [exact (dowp_trigger V NatD SA FLT FBT kop (inr (inr tt)) half R s)|].
rewrite (kop_E (inr tt) half). reflexivity.
Qed.

Definition negK : CONT B2 (Compat.itree ST B2) :=
@Build_CONT B2 (Compat.itree ST B2) (fun v : bool => pure ST B2 (negb v))
  (from_discrete_cont _).

(* the task of n steps is retried until a coin flip says it succeeded *)
Variable n : nat.

(* an attempt: the task *)
Definition attempt (_ : unit) : PR := inj U (task n).

(* the test: did the attempt fail *)
Definition failed (_ : unit) : Compat.itree ST B2 := fbind flipT negK.

(* the forever loop, left by a break when the attempt succeeded *)
Definition retry : PR :=
midloop unit ansK A2 rGL rGB failed attempt (pure ST ND) tt.

Definition again : unit -> PR :=
seq unit ansK A2 rGL rGB (pure ST ND) attempt.

(* the while loop: as long as the attempt failed, attempt again *)
Definition loop (x : unit) : PR := whileV ST unit failed again x.

(* an attempt, then the while loop *)
Definition straight : PR := fbind (attempt tt) (vdC ST unit loop).

(* the program with the break is congruent to the one without *)
Theorem retry_cong : cc_cong ND ansK A2 rGL rGB ND retry straight.
Proof.
exact (midloop_cong unit ansK A2 rGL rGB failed attempt (pure ST ND) tt).
Qed.

(* the weakest precondition of the program: its denotation *)
Definition rwp (Q : CONT (DS ND) V) (s : nat) : V :=
fonc (ev retry (curQ V NatD ND Q)) s.

Lemma kwp_failed (x : unit) (R : CONT (DS B2) V) (s : nat) :
kwp B2 (failed x) R s = mix half (fonc R (false, s)) (fonc R (true, s)).
Proof.
unfold failed, fbind, kwp. rewrite dowp_bind.
change (kwp B2 flipT (dbind_post V NatD SA FLT FBT kop B2 B2 negK R) s =
  mix half (fonc R (false, s)) (fonc R (true, s))).
rewrite kwp_flip. rewrite !dbind_post_apply.
change (mix half (dowp V NatD SA FLT FBT kop B2
    (ret_tree SA FLT FBT B2 false) R s)
  (dowp V NatD SA FLT FBT kop B2 (ret_tree SA FLT FBT B2 true) R s) =
  mix half (fonc R (false, s)) (fonc R (true, s))).
rewrite !dowp_ret. reflexivity.
Qed.

Lemma kwp_again (x : unit) (Q : CONT (DS ND) V) (s : nat) :
kwp ND (again x) Q s = swp V SE UP U (task n) Q s.
Proof.
unfold again, seq. rewrite fbind_pure. exact (kwp_inj U (task n) Q s).
Qed.

(* one round of the while loop *)
Lemma kwp_round (x : unit) (J Q : CONT (DS ND) V) (s : nat) :
kwp B2 (failed x) (DITWhile.bpost ST unit V NatD kop again x J Q) s =
mix half (fonc Q (x, s)) (swp V SE UP U (task n) J s).
Proof.
rewrite kwp_failed, bpost_false, bpost_true.
change (mix half (fonc Q (x, s)) (kwp ND (again x) J s) =
  mix half (fonc Q (x, s)) (swp V SE UP U (task n) J s)).
rewrite kwp_again. reflexivity.
Qed.

(* the postcondition of the first attempt: the wp of the while loop *)
Definition after (Q : CONT (DS ND) V) : CONT (DS ND) V :=
dbind_post V NatD SA FLT FBT kop ND ND (vdC ST unit loop) Q.

Lemma after_apply (Q : CONT (DS ND) V) (x : unit) (s : nat) :
fonc (after Q) (x, s) = kwp ND (loop x) Q s.
Proof. reflexivity. Qed.

(* the program: the task, then the while loop *)
Theorem rwp_eq (Q : CONT (DS ND) V) (s : nat) :
rwp Q s = swp V SE UP U (task n) (after Q) s.
Proof.
unfold rwp, retry.
rewrite (ev_transfer_mid unit ansK A2 rGL rGB failed attempt (pure ST ND)
  tauK tt (curQ V NatD ND Q)).
change (fonc (ev straight (curQ V NatD ND Q)) s =
  swp V SE UP U (task n) (after Q) s).
rewrite <- kwp_ev. unfold straight, fbind, kwp. rewrite dowp_bind.
exact (kwp_inj U (task n) (after Q) s).
Qed.

(* the two loop rules, on the while loop *)
Theorem loop_lower (Q : CONT (DS ND) V) (K : nat -> CONT (DS ND) V) :
(forall x s, fonc (K 0) (x, s) <= bot) ->
(forall k x s, fonc (K (S k)) (x, s) <=
  mix half (fonc Q (x, s)) (swp V SE UP U (task n) (K k) s)) ->
forall k x s, fonc (K k) (x, s) <= kwp ND (loop x) Q s.
Proof.
intros H0 H1.
refine (whileV_lower ST unit V NatD kop failed again Q K H0 _).
intros k x s.
change (fonc (K (S k)) (x, s) <=
  kwp B2 (failed x) (DITWhile.bpost ST unit V NatD kop again x (K k) Q) s).
rewrite kwp_round. exact (H1 k x s).
Qed.

Theorem loop_upper (Q J : CONT (DS ND) V) :
(forall x s, mix half (fonc Q (x, s)) (swp V SE UP U (task n) J s) <=
  fonc J (x, s)) ->
forall x s, kwp ND (loop x) Q s <= fonc J (x, s).
Proof.
intro H.
refine (whileV_upper ST unit V NatD kop failed again Q J _).
intros x s.
change (kwp B2 (failed x)
  (DITWhile.bpost ST unit V NatD kop again x J Q) s <= fonc J (x, s)).
rewrite kwp_round. exact (H x s).
Qed.

(* a constant postcondition q *)
Hypothesis mix_mono : forall x y y' : V, y <= y' ->
  mix half x y <= mix half x y'.
Variable q : V.

Local Abbreviation Qq := (dQ V unit (fun _ _ => q)).

(* the approximations: least, then one round *)
Fixpoint cs (k : nat) : V :=
match k with 0 => bot | S k => mix half q (cs k) end.

Lemma loop_cs (k : nat) (x : unit) (s : nat) : cs k <= kwp ND (loop x) Qq s.
Proof.
refine (loop_lower Qq (fun k => dQ V unit (fun _ _ => cs k)) _ _ k x s).
- intros x' s'. apply refl.
- intros k' x' s'.
  change (mix half q (cs k') <=
    mix half q (swp V SE UP U (task n) (dQ V unit (fun _ _ => cs k')) s')).
  apply mix_mono. apply task_lower. apply refl.
Qed.

(* lower bound on the program: every approximation *)
Theorem rwp_lower (k : nat) (s : nat) : cs k <= rwp Qq s.
Proof.
rewrite rwp_eq. apply task_lower. rewrite after_apply. apply loop_cs.
Qed.

(* upper bound on the program: an element above one round of itself *)
Theorem rwp_upper (c : V) (s : nat) : mix half q c <= c -> rwp Qq s <= c.
Proof.
intro H. rewrite rwp_eq. apply task_upper. intros [x s'].
rewrite after_apply.
refine (loop_upper Qq (dQ V unit (fun _ _ => c)) _ x s').
intros x' s''.
change (mix half q (swp V SE UP U (task n) (dQ V unit (fun _ _ => c)) s'')
  <= c).
apply (trans _ _ _ (mix_mono q _ c
  (task_upper V n c (dQ V unit (fun _ _ => c)) s''
    (dQ_const V unit c))) H).
Qed.

End Retry.

Local Open Scope R_scope.

(* the powers of 1/2 are below every positive number *)
Lemma half_pow_small (e : R) : 0 < e -> exists N : nat, (1 / 2) ^ N < e.
Proof.
intro He.
assert (Ha : Rabs (1 / 2) < 1) by (rewrite Rabs_pos_eq; lra).
destruct (pow_lt_1_zero (1 / 2) Ha e He) as [N HN].
exists N. specialize (HN N (Nat.le_refl N)).
rewrite Rabs_pos_eq in HN; [exact HN|]. apply pow_le. lra.
Qed.

Lemma half_pow_range (k : nat) : 0 <= (1 / 2) ^ k <= 1.
Proof.
induction k as [|k IH]; simpl; lra.
Qed.

(* probabilities: the program succeeds with probability 1 *)
Section RetryProb.

Variable n : nat.

Lemma ui_mix_mono_r (x y y' : UI) :
ord (p := UI) y y' -> ord (p := UI) (ui_mix half x y) (ui_mix half x y').
Proof.
intro H.
exact (@er_mix_mono (pval half) (pval_range half) _ _ _ _ (er_le_refl _) H).
Qed.

Local Abbreviation bv := (bval ENNReal_CPO er_one).

(* the approximations are 1 - (1/2)^k *)
Lemma csU_val (k : nat) :
exists H, bv (cs UI ui_mix ui_one k) = @er_of_R (1 - (1 / 2) ^ k) H.
Proof.
induction k as [|k [H E]].
- assert (H : 0 <= 1 - (1 / 2) ^ 0) by (simpl; lra). exists H.
  change (@er_of_R 0 (Rle_refl 0) = @er_of_R (1 - (1 / 2) ^ 0) H).
  apply er_of_R_eq. simpl. lra.
- assert (H' : 0 <= 1 - (1 / 2) ^ S k)
    by (pose proof (half_pow_range (S k)); lra).
  exists H'.
  change (@er_mix (1 / 2) half_range er_one (bv (cs UI ui_mix ui_one k)) =
    @er_of_R (1 - (1 / 2) ^ S k) H').
  rewrite E. unfold er_one. rewrite er_mix_of_R. apply er_of_R_eq.
  simpl. lra.
Qed.

Theorem retry_succeeds (s : nat) :
rwp UI ui_mix ui_mix_cont n (dQ UI unit (fun _ _ => ui_one)) s = ui_one.
Proof.
set (p := rwp UI ui_mix ui_mix_cont n (dQ UI unit (fun _ _ => ui_one)) s).
apply (antisym (p := UI)).
- exact (bval_le ENNReal_CPO er_one p).
- assert (HK : forall k, er_le (bv (cs UI ui_mix ui_one k)) (bv p))
    by (intro k;
        exact (rwp_lower UI ui_mix ui_mix_cont n ui_mix_mono_r ui_one k s)).
  change (er_le er_one (bv p)).
  destruct (bv p) as [a|]; [|exact I].
  change (1 <= nn_val a). apply Rnot_lt_le. intro Hlt.
  destruct (half_pow_small (1 - nn_val a) ltac:(lra)) as [N HN].
  specialize (HK N). destruct (csU_val N) as [H E]. rewrite E in HK.
  change (1 - (1 / 2) ^ N <= nn_val a) in HK. lra.
Qed.

End RetryProb.

(* costs: each flip costs 1 *)
Definition mix1 (p : Pr) (x y : KV) : KV := er_plus er_one (er_mixP p x y).

Lemma mix1_cont (p : Pr) :
is_continuous (P1 := PROD_DCPO KV KV) (P2 := KV)
  (fun xy => mix1 p (fst xy) (snd xy)).
Proof.
exact (comp_is_continuous (P1 := PROD_DCPO KV KV) (P2 := KV) (P3 := KV)
  (er_plus er_one) (fun xy => er_mixP p (fst xy) (snd xy))
  (er_plus_cont_right er_one) (er_mixP_cont p)).
Qed.

Lemma mix1_mono (x y y' : KV) :
ord (p := KV) y y' -> ord (p := KV) (mix1 half x y) (mix1 half x y').
Proof.
intro H. apply er_plus_mono_right.
exact (@er_mix_mono (pval half) (pval_range half) _ _ _ _ (er_le_refl x) H).
Qed.

Lemma two_nonneg : 0 <= 2.
Proof. lra. Qed.

Definition two : KV := @er_of_R 2 two_nonneg.

(* one round from 2 gives 2 *)
Lemma mix1_two : mix1 half er_zero two = two.
Proof.
unfold mix1, er_mixP, two, er_one.
change er_zero with (@er_of_R 0 (Rle_refl 0)).
change (pval half) with (1 / 2).
rewrite er_mix_of_R, er_plus_of_R. apply er_of_R_eq. lra.
Qed.

(* the approximations are 2 - 2 (1/2)^k *)
Lemma csK_val (k : nat) :
exists H, cs KV mix1 er_zero k = @er_of_R (2 - 2 * (1 / 2) ^ k) H.
Proof.
induction k as [|k [H E]].
- assert (H : 0 <= 2 - 2 * (1 / 2) ^ 0) by (simpl; lra). exists H.
  change (@er_of_R 0 (Rle_refl 0) = @er_of_R (2 - 2 * (1 / 2) ^ 0) H).
  apply er_of_R_eq. simpl. lra.
- assert (H' : 0 <= 2 - 2 * (1 / 2) ^ S k)
    by (pose proof (half_pow_range (S k)); lra).
  exists H'.
  change (mix1 half er_zero (cs KV mix1 er_zero k) =
    @er_of_R (2 - 2 * (1 / 2) ^ S k) H').
  rewrite E. unfold mix1, er_mixP, er_one.
  change er_zero with (@er_of_R 0 (Rle_refl 0)).
  change (pval half) with (1 / 2).
  rewrite er_mix_of_R, er_plus_of_R. apply er_of_R_eq. simpl. lra.
Qed.

(* the program flips the coin 2 times on average *)
Theorem retry_attempts (n s : nat) :
rwp KV mix1 mix1_cont n (dQ KV unit (fun _ _ => er_zero)) s = two.
Proof.
set (p := rwp KV mix1 mix1_cont n (dQ KV unit (fun _ _ => er_zero)) s).
apply er_le_antisym.
- refine (rwp_upper KV mix1 mix1_cont n mix1_mono er_zero two s _).
  rewrite mix1_two. apply er_le_refl.
- assert (HK : forall k, er_le (cs KV mix1 er_zero k) p)
    by (intro k; exact (rwp_lower KV mix1 mix1_cont n mix1_mono er_zero k s)).
  destruct p as [a|]; [|exact I].
  change (2 <= nn_val a). apply Rnot_lt_le. intro Hlt.
  destruct (half_pow_small ((2 - nn_val a) / 2) ltac:(lra)) as [N HN].
  specialize (HK N). destruct (csK_val N) as [H E]. rewrite E in HK.
  change (2 - 2 * (1 / 2) ^ N <= nn_val a) in HK. lra.
Qed.
