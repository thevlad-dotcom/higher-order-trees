From Stdlib Require Import FunctionalExtensionality PropExtensionality.
From Stdlib Require Import Arith Bool.
From Logic Require Import LiberalTruth Truth.
From HO Require Export CallccKGen DITWhile OneState.

Unset Implicit Arguments.

(* the rolling rule of least fixed points *)
Lemma ffix_roll (X Y : CPO) (F : Y -> X) (G : X -> Y) :
is_continuous F -> is_continuous G ->
ffix (X := X) (fun x => F (G x)) = F (ffix (X := Y) (fun y => G (F y))).
Proof.
intros HF HG.
assert (HFG := comp_is_continuous (P1 := X) (P2 := Y) (P3 := X) F G HF HG).
assert (HGF := comp_is_continuous (P1 := Y) (P2 := X) (P3 := Y) G F HG HF).
apply antisym.
- apply (proj2 (Kleene _ HFG)).
  change (F (G (F (ffix (X := Y) (fun y => G (F y))))) =
    F (ffix (X := Y) (fun y => G (F y)))).
  f_equal. exact (ffix_fixpoint_eq _ HGF).
- assert (Hb : ffix (X := Y) (fun y => G (F y)) <=
    G (ffix (X := X) (fun x => F (G x)))).
  { apply (proj2 (Kleene _ HGF)).
    change (G (F (G (ffix (X := X) (fun x => F (G x))))) =
      G (ffix (X := X) (fun x => F (G x)))).
    f_equal. exact (ffix_fixpoint_eq _ HFG). }
  assert (E : F (G (ffix (X := X) (fun x => F (G x)))) =
    ffix (X := X) (fun x => F (G x))) by exact (ffix_fixpoint_eq _ HFG).
  rewrite <- E.
  exact (continuous_implies_monotonic _ HF _ _ Hb).
Qed.


(* a strict continuous function that commutes with the steps maps least fixed point to least fixed point *)
Lemma ffix_fusion (X Y : CPO) (H : X -> Y) (f : X -> X) (g : Y -> Y) :
is_continuous H -> is_continuous f -> is_continuous g ->
H bot = bot -> (forall x, H (f x) = g (H x)) -> H (ffix f) = ffix g.
Proof.
intros HH Hf Hg Hb Hc.
apply antisym.
- apply (ffix_ind (X := X) f (fun x => H x <= ffix g)).
  + exact (continuous_implies_monotonic _ Hf).
  + exact (admissible_le H (ffix g) HH).
  + rewrite Hb. apply bot_least.
  + intros x Hx. rewrite Hc. rewrite <- (ffix_fixpoint_eq g Hg).
    exact (continuous_implies_monotonic _ Hg _ _ Hx).
- apply (proj2 (Kleene _ Hg)).
  change (g (H (ffix f)) = H (ffix f)).
  rewrite <- Hc. f_equal. exact (ffix_fixpoint_eq f Hf).
Qed.

(* while loops, and forever loops left by a abort to the continuation of call/cc *)
Section While.

(* the states, the results, and the other effect *)
Variable St : Type.
Variable ansA : PADM.
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation ND := (discrete_DCPO St).
Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL ND ansA) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB ND) GB2).
Local Abbreviation TP := (T12 ccop A2 (ccGL ND ansA) (ccGB ND) GL2 GB2 ND).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB ND).
Local Abbreviation PR := (Compat.itree ST ND).
Local Abbreviation toT := (gof_tree SA GL GB ND).
Local Abbreviation ofT := (gas_tree SA GL GB ND).
Local Abbreviation toTC := (gfoldTC SA GL GB ND).
Local Abbreviation ofTC := (gunfoldTC SA GL GB ND).
Local Abbreviation ccT := (CallccKGen.ccT ND ansA A2 GL2 GB2).
Local Abbreviation ccong := (CallccKGen.cc_cong ND ansA A2 GL2 GB2 ND).
Local Abbreviation X := (EXP_CPO St PR).
Local Abbreviation LT := (GSL SA GL TP).
Local Abbreviation BT := (GSB SA GB TP).
Local Abbreviation R := (pob ansA TP).
Local Abbreviation KD := (CONT_DCPO ND R).
Local Abbreviation HD := (CONT_DCPO KD TT).
Local Abbreviation thrk := (CallccKGen.thrk ND ansA A2 GL2 GB2).
Local Abbreviation abortKC := (CallccKGen.abortKC ND ansA A2 GL2 GB2).
Local Abbreviation abortK := (CallccKGen.abortK ND ansA A2 GL2 GB2).
Local Abbreviation NR := (CallccKGen.NR ND ansA A2 GL2 GB2).
Local Abbreviation BD := (discrete_DCPO bool).
Local Abbreviation TB := (Compat.itree ST BD).

(* a function on states, as a continuous function *)
Definition dC (phi : St -> PR) : CONT ND PR :=
@Build_CONT ND PR phi (@from_discrete_cont St PR phi).

Lemma dC_continuous : is_continuous (P1 := X) (P2 := CONT_DCPO ND PR) dC.
Proof.
apply into_cont. intro y. exact (apply_exp_cont (A := St) (B := PR) y).
Qed.

(* f, then g *)
Definition seq (f g : St -> PR) (x : St) : PR := fbind (f x) (dC g).

Lemma seq_continuous (f : St -> PR) :
is_continuous (P1 := X) (P2 := X) (seq f).
Proof.
apply (exp_is_continuous (P := X) (A := St) (B := PR)).
intro x.
exact (comp_is_continuous (P1 := X) (P2 := CONT_DCPO ND PR) (P3 := PR)
  (fun g => fbind (f x) g) dC (@fbind_is_continuous_snd ST ND ND (f x))
  dC_continuous).
Qed.

(* the forever loop with body f, from x0 *)
Definition forever (f : St -> PR) (x0 : St) : PR := ffix (X := X) (seq f) x0.

(* loops whose test is a tree that returns a boolean *)
Section Test.

Variable t : St -> TB.

(* at y: f if the test returns true, g if it returns false *)
Definition branch (f g : St -> PR) (y : St) : CONT BD PR :=
@Build_CONT BD PR (fun v : bool => if v then f y else g y)
  (@from_discrete_cont bool PR (fun v : bool => if v then f y else g y)).

(* one round of the while loop with body b *)
Definition wstep (b : St -> PR) (phi : St -> PR) (x : St) : PR :=
fbind (t x) (branch (seq b phi) (pure ST ND) x).

Lemma wstep_continuous (b : St -> PR) :
is_continuous (P1 := X) (P2 := X) (wstep b).
Proof.
apply (exp_is_continuous (P := X) (A := St) (B := PR)).
intro x.
apply (comp_is_continuous (P1 := X) (P2 := CONT_DCPO BD PR) (P3 := PR)
  (fun k => fbind (t x) k) (fun phi => branch (seq b phi) (pure ST ND) x)
  (@fbind_is_continuous_snd ST BD ND (t x))).
apply into_cont. intros [|].
- change (is_continuous (P1 := X) (P2 := PR) (fun phi : X => seq b phi x)).
  exact (comp_is_continuous (P1 := X) (P2 := X) (P3 := PR)
    (fun f : X => f x) (seq b) (apply_exp_cont (A := St) (B := PR) x)
    (seq_continuous b)).
- exact (cst_is_continuous (P1 := X) (P2 := PR) (pure ST ND x)).
Qed.

(* the while loop with body b, from x0 *)
Definition whileP (b : St -> PR) (x0 : St) : PR := ffix (X := X) (wstep b) x0.


(* a forever loop with a break between b1 and b2 *)
Section Mid.

Variables b1 b2 : St -> PR.

(* after b1: the test, then b2 if it returns true, else the abort to k *)
Definition mid (k : CONT ND R) (y : St) : PR :=
fbind (t y) (branch b2 (fonc (thrk k)) y).

(* the body of the forever loop: b1, then the test *)
Definition brk (k : CONT ND R) : St -> PR := seq b1 (mid k).

(* one round of the rotated loop: the test, then b2 and b1 *)
Definition rstep (k : CONT ND R) (psi : St -> PR) : St -> PR :=
seq (mid k) (seq b1 psi).

Lemma rstep_continuous (k : CONT ND R) :
is_continuous (P1 := X) (P2 := X) (rstep k).
Proof.
exact (comp_is_continuous (P1 := X) (P2 := X) (P3 := X)
  (seq (mid k)) (seq b1) (seq_continuous (mid k)) (seq_continuous b1)).
Qed.

(* phi, then the abort to k *)
Definition thenabort (k : CONT ND R) (phi : St -> PR) : St -> PR :=
fun y => fbind (phi y) (thrk k).

Lemma thenabort_continuous (k : CONT ND R) :
is_continuous (P1 := X) (P2 := X) (thenabort k).
Proof.
apply (exp_is_continuous (P := X) (A := St) (B := PR)).
intro y.
exact (comp_is_continuous (P1 := X) (P2 := PR) (P3 := PR)
  (fun m => fbind m (thrk k)) (fun phi : X => phi y)
  (@fbind_is_continuous_fst ST ND ND (thrk k))
  (apply_exp_cont (A := St) (B := PR) y)).
Qed.

(* the rotated loop is the while loop, then the abort to k *)
Lemma rloop_eq (k : CONT ND R) :
ffix (X := X) (rstep k) = thenabort k (whileP (seq b2 b1)).
Proof.
symmetry. unfold whileP.
apply (ffix_fusion X X (thenabort k) (wstep (seq b2 b1)) (rstep k)
  (thenabort_continuous k) (wstep_continuous (seq b2 b1)) (rstep_continuous k)).
- extensionality y. apply fbind_fbot.
- intro phi. extensionality y. unfold thenabort, wstep, rstep, seq, mid.
  rewrite !fbind_assoc. f_equal. apply CONT_equal. extensionality v.
  destruct v; cbn [kcomp fonc branch].
  + rewrite !fbind_assoc. f_equal. apply CONT_equal. extensionality z.
    change (fbind (b1 z) (@kcomp _ _ _ _ (dC phi) (thrk k)) =
      fbind (b1 z) (dC (fun y0 : St => fbind (phi y0) (thrk k)))).
    f_equal. apply CONT_equal. extensionality w. reflexivity.
  + rewrite fbind_pure.
    change (fonc (thrk k) y = fbind (abortK (fonc k y)) (dC (seq b1 (thenabort k phi)))).
    rewrite (CallccKGen.fbind_abortK ND ansA A2 GL2 GB2). reflexivity.
Qed.

(* the body of call/cc: b1, then the while loop, then the abort to k *)
Lemma outer_cont (x0 : St) :
is_continuous (P1 := KD) (P2 := TT)
  (fun k => toT (fbind (seq b1 (whileP (seq b2 b1)) x0) (thrk k))).
Proof.
exact (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := TT) toT
  (fun k => fbind (seq b1 (whileP (seq b2 b1)) x0) (thrk k)) (cont toTC)
  (comp_is_continuous (P1 := KD) (P2 := CONT_DCPO ND PR) (P3 := PR)
     (fun g => fbind (seq b1 (whileP (seq b2 b1)) x0) g) (fun k => thrk k)
     (@fbind_is_continuous_snd ST ND ND (seq b1 (whileP (seq b2 b1)) x0))
     (ccomp_continuous_arg ND R PR abortKC))).
Qed.

Definition outer (x0 : St) : HD :=
@Build_CONT KD TT
  (fun k => toT (fbind (seq b1 (whileP (seq b2 b1)) x0) (thrk k)))
  (outer_cont x0).

(* at k, the body is the forever loop with the break *)
Theorem outer_at (x0 : St) (k : CONT ND R) :
fonc (outer x0) k = toT (forever (brk k) x0).
Proof.
change (toT (fbind (seq b1 (whileP (seq b2 b1)) x0) (thrk k)) =
  toT (forever (brk k) x0)).
f_equal. unfold forever.
replace (seq (brk k)) with (fun phi : X => seq b1 (seq (mid k) phi)).
2: { extensionality phi. extensionality x. unfold brk, seq.
     symmetry. rewrite fbind_assoc. f_equal.
     apply CONT_equal. extensionality y. reflexivity. }
rewrite (ffix_roll X X (seq b1) (seq (mid k))
  (seq_continuous b1) (seq_continuous (mid k))).
change (fbind (seq b1 (whileP (seq b2 b1)) x0) (thrk k) =
  seq b1 (ffix (X := X) (rstep k)) x0).
rewrite rloop_eq. unfold seq. rewrite fbind_assoc. f_equal.
apply CONT_equal. extensionality y. reflexivity.
Qed.

(* the forever loop with the break, inside call/cc *)
Definition midloop (x0 : St) : PR := ccT (outer x0).

(* it is congruent to b1, then the while loop, by equation 2 *)
Theorem midloop_cong (x0 : St) :
ccong (midloop x0) (seq b1 (whileP (seq b2 b1)) x0).
Proof.
apply cong_eqn. apply (CallccKGen.cc_bind_esc ND ansA A2 GL2 GB2).
intro k. reflexivity.
Qed.

(* for any interpretation of the other effect, the denotations are equal *)
Theorem ev_transfer_mid
(tauE : forall a : A2, CONT (LT (inr a)) (NR (BT (inr a))))
(x0 : St) (kappa : CONT ND R) :
CallccKGen.ev ND ansA A2 GL2 GB2 tauE (midloop x0) kappa =
CallccKGen.ev ND ansA A2 GL2 GB2 tauE (seq b1 (whileP (seq b2 b1)) x0) kappa.
Proof.
exact (CallccKGen.cc_cong_ev ND ansA A2 GL2 GB2 tauE _ _ kappa
  (midloop_cong x0)).
Qed.

End Mid.

End Test.

(* a test that only computes a boolean *)
Definition tst (c : St -> bool) (x : St) : TB := pure ST BD (c x).

(* the while loop with the boolean test c *)
Definition whileC (c : St -> bool) (b : St -> PR) (x0 : St) : PR :=
whileP (tst c) b x0.

(* the break at the start, with the boolean test c, and the body b *)
Definition brkloop (c : St -> bool) (b : St -> PR) (x0 : St) : PR :=
midloop (tst c) (pure ST ND) b x0.

(* at k, the body is the forever loop with the break at the start *)
Theorem brkloop_at (c : St -> bool) (b : St -> PR) (x0 : St)
(k : CONT ND R) :
fonc (outer (tst c) (pure ST ND) b x0) k =
toT (forever (fun x => if c x then b x else abortK (fonc k x)) x0).
Proof.
rewrite outer_at. f_equal. f_equal.
extensionality x. unfold brk, seq. rewrite fbind_pure.
change (fbind (pure ST BD (c x)) (branch b (fonc (thrk k)) x) =
  (if c x then b x else abortK (fonc k x))).
rewrite fbind_pure. reflexivity.
Qed.

(* with the break at the start, it is congruent to the while loop *)
Theorem brkloop_cong (c : St -> bool) (b : St -> PR) (x0 : St) :
ccong (brkloop c b x0) (whileC c b x0).
Proof.
assert (E1 : seq b (pure ST ND) = b).
{ extensionality x. unfold seq.
  replace (dC (pure ST ND)) with (fret ST ND); [apply fbind_fret_right | ].
  apply CONT_equal. extensionality y. reflexivity. }
assert (H := midloop_cong (tst c) (pure ST ND) b x0).
rewrite E1 in H. unfold seq in H. rewrite fbind_pure in H.
exact H.
Qed.

(* for any interpretation of the other effect, the denotations are equal *)
Theorem ev_transfer (c : St -> bool) (b : St -> PR)
(tauE : forall a : A2, CONT (LT (inr a)) (NR (BT (inr a))))
(x0 : St) (kappa : CONT ND R) :
CallccKGen.ev ND ansA A2 GL2 GB2 tauE (brkloop c b x0) kappa =
CallccKGen.ev ND ansA A2 GL2 GB2 tauE (whileC c b x0) kappa.
Proof.
exact (CallccKGen.cc_cong_ev ND ansA A2 GL2 GB2 tauE _ _ kappa
  (brkloop_cong c b x0)).
Qed.

End While.

(* the while rule, for partial correctness *)
Section WhileLogic.

Variable St : Type.
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation LT := liberal_truth_CPO.
Local Abbreviation ansT := (const_padm LT).
Local Abbreviation ND := (discrete_DCPO St).
Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL ND ansT) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB ND) GB2).
Local Abbreviation TP := (T12 ccop A2 (ccGL ND ansT) (ccGB ND) GL2 GB2 ND).
Local Abbreviation ST := (GSigT SA GL GB ND).
Local Abbreviation PR := (Compat.itree ST ND).
Local Abbreviation LTS := (GSL SA GL TP).
Local Abbreviation BTS := (GSB SA GB TP).
Local Abbreviation NR := (CallccKGen.NR ND ansT A2 GL2 GB2).
Local Abbreviation X := (EXP_CPO St PR).
Local Abbreviation BD := (discrete_DCPO bool).
Local Abbreviation TB := (Compat.itree ST BD).

(* the interpretation of the other effect, on truth values *)
Variable tauE : forall a : A2, CONT (LTS (inr a)) (NR (BTS (inr a))).

Local Abbreviation evC := (CallccKGen.evC ND ansT A2 GL2 GB2 tauE).
Local Abbreviation evM := (CallccKGen.evM ND ansT A2 GL2 GB2 tauE).

(* weakest liberal preconditions *)
Definition cwp (m : PR) (Q : CONT ND LT) : LT :=
CallccKGen.ev ND ansT A2 GL2 GB2 tauE m Q.

(* a predicate on states, as a postcondition *)
Definition post (Q : St -> Prop) : CONT ND LT :=
@Build_CONT ND LT Q (@from_discrete_cont St LT Q).

(* the rule of consequence *)
Lemma cwp_conseq (m : PR) (Q1 Q2 : CONT ND LT) :
(forall y, fonc Q1 y -> fonc Q2 y) -> cwp m Q1 -> cwp m Q2.
Proof.
intro H.
exact (continuous_implies_monotonic _
  (cont (fonc evC (gof_tree _ _ _ ND m))) Q2 Q1 H).
Qed.

(* the triple {P} f {Q}: from x with P x, f x returns only states with Q *)
Definition choare (P : St -> Prop) (f : St -> PR) (Q : St -> Prop) : Prop :=
forall x, P x -> cwp (f x) (post Q).

(* the rule of consequence, for triples *)
Theorem choare_conseq (P P' Q Q' : St -> Prop) (f : St -> PR) :
(forall x, P' x -> P x) -> choare P f Q -> (forall x, Q x -> Q' x) ->
choare P' f Q'.
Proof.
intros HP H HQ x Hx.
exact (cwp_conseq (f x) (post Q) (post Q') HQ (H x (HP x Hx))).
Qed.

(* f, then g: the triple of g holds after the one of f *)
Theorem choare_seq (P R Q : St -> Prop) (f g : St -> PR) :
choare P f R -> choare R g Q -> choare P (seq St ansT A2 GL2 GB2 f g) Q.
Proof.
intros Hf Hg x Hx. unfold seq.
unfold cwp. rewrite CallccKGen.ev_bind. fold (cwp (f x)).
apply (cwp_conseq (f x) (post R)); [intros y Hy; exact (Hg y Hy) | ].
exact (Hf x Hx).
Qed.

(* weakest liberal preconditions of a test *)
Definition twp (m : TB) (Q : CONT BD LT) : LT :=
fonc (evM BD m : CONT (CONT_DCPO BD LT) LT) Q.

(* the postcondition of a test: A if it returns true, B if false *)
Definition bpost (A B : Prop) : CONT BD LT :=
@Build_CONT BD LT (fun v : bool => if v then A else B)
  (@from_discrete_cont bool LT (fun v : bool => if v then A else B)).

(* the triple of a test: from y with P y, Pt y if it returns true, else Pf y *)
Definition ctest (P : St -> Prop) (t : St -> TB) (Pt Pf : St -> Prop) : Prop :=
forall y, P y -> twp (t y) (bpost (Pt y) (Pf y)).

(* the interpretation, as weakest preconditions with one state *)
Local Abbreviation op1 := (OneState.op1 LT SA LTS BTS evM).

Lemma cwp_one (m : PR) (Q : CONT ND LT) :
cwp m Q = dowp LT Monad.Iter.U SA LTS BTS op1 ND m (post1 LT ND Q) tt.
Proof.
rewrite (dowp_one LT SA LTS BTS evM ND m Q).
symmetry. exact (CallccKGen.evM_ev_at ND ansT A2 GL2 GB2 tauE m Q).
Qed.

Lemma twp_one (m : TB) (Q : CONT BD LT) :
twp m Q = dowp LT Monad.Iter.U SA LTS BTS op1 BD m (post1 LT BD Q) tt.
Proof.
rewrite (dowp_one LT SA LTS BTS evM BD m Q). reflexivity.
Qed.

(* the while rule *)
Theorem choare_while (t : St -> TB) (b : St -> PR) (Inv It If : St -> Prop) :
ctest Inv t It If -> choare It b Inv ->
choare Inv (whileP St ansT A2 GL2 GB2 t b) If.
Proof.
intros Ht Hb x Hx.
assert (E : whileP St ansT A2 GL2 GB2 t b x = whileV ST St t b x)
  by reflexivity.
rewrite E, cwp_one.
refine (phoare_whileV ST St Monad.Iter.U op1 t b (post1 LT ND (post Inv))
  (fun y => post1 LT BD (bpost (It y) (If y))) (post1 LT ND (post If))
  _ _ _ x tt Hx).
- intros y [] Hy. rewrite <- twp_one. exact (Ht y Hy).
- intros y [] Hy. rewrite <- cwp_one. exact (Hb y Hy).
- intros y [] Hy. exact Hy.
Qed.

(* a triple holds for the loop with the break iff for b1, then the while loop *)
Theorem choare_transfer_mid (t : St -> TB) (b1 b2 : St -> PR)
(P Q : St -> Prop) :
(choare P (midloop St ansT A2 GL2 GB2 t b1 b2) Q <->
 choare P (seq St ansT A2 GL2 GB2 b1
   (whileP St ansT A2 GL2 GB2 t (seq St ansT A2 GL2 GB2 b2 b1))) Q).
Proof.
unfold choare.
split; intros H x Hx.
- unfold cwp.
  rewrite <- (ev_transfer_mid St ansT A2 GL2 GB2 t b1 b2 tauE x).
  exact (H x Hx).
- unfold cwp.
  rewrite (ev_transfer_mid St ansT A2 GL2 GB2 t b1 b2 tauE x).
  exact (H x Hx).
Qed.

(* the rule for the forever loop with the break between b1 and b2 *)
Theorem choare_midloop (t : St -> TB) (b1 b2 : St -> PR)
(P Q Inv It : St -> Prop) :
choare P b1 Inv -> ctest Inv t It Q ->
choare It (seq St ansT A2 GL2 GB2 b2 b1) Inv ->
choare P (midloop St ansT A2 GL2 GB2 t b1 b2) Q.
Proof.
intros H1 Ht H2.
apply (choare_transfer_mid t b1 b2 P Q).
exact (choare_seq P Inv Q b1 _ H1
  (choare_while t (seq St ansT A2 GL2 GB2 b2 b1) Inv It Q Ht H2)).
Qed.

(* a test that only computes a boolean *)
Lemma ctest_tst (c : St -> bool) (Inv : St -> Prop) :
ctest Inv (tst St ansT A2 GL2 GB2 c)
  (fun x => Inv x /\ c x = true) (fun x => Inv x /\ c x = false).
Proof.
intros y Hy. unfold twp.
assert (E : evM BD (tst St ansT A2 GL2 GB2 c y) = ret NR BD (c y))
  by exact (@mmor_ret _ _ evM BD (c y)).
rewrite E.
change (fonc (bpost (Inv y /\ c y = true) (Inv y /\ c y = false)) (c y)).
destruct (c y); cbn; split; [exact Hy | reflexivity | exact Hy | reflexivity].
Qed.

(* the while rule, for a boolean test *)
Theorem choare_whileC (c : St -> bool) (b : St -> PR) (Inv : St -> Prop) :
choare (fun x => Inv x /\ c x = true) b Inv ->
choare Inv (whileC St ansT A2 GL2 GB2 c b) (fun x => Inv x /\ c x = false).
Proof.
intro Hb.
exact (choare_while (tst St ansT A2 GL2 GB2 c) b Inv _ _ (ctest_tst c Inv) Hb).
Qed.

(* a triple holds for the forever loop with break iff for the while loop *)
Theorem choare_transfer (c : St -> bool) (b : St -> PR) (P Q : St -> Prop) :
(choare P (brkloop St ansT A2 GL2 GB2 c b) Q <->
 choare P (whileC St ansT A2 GL2 GB2 c b) Q).
Proof.
unfold choare.
split; intros H x Hx.
- unfold cwp.
  rewrite <- (ev_transfer St ansT A2 GL2 GB2 c b tauE x). exact (H x Hx).
- unfold cwp.
  rewrite (ev_transfer St ansT A2 GL2 GB2 c b tauE x). exact (H x Hx).
Qed.

(* the rule for the forever loop with break: transfer, then the while rule *)
Theorem choare_brkloop (c : St -> bool) (b : St -> PR) (P Q Inv : St -> Prop) :
(forall x, P x -> Inv x) ->
choare (fun x => Inv x /\ c x = true) b Inv ->
(forall x, Inv x /\ c x = false -> Q x) ->
choare P (brkloop St ansT A2 GL2 GB2 c b) Q.
Proof.
intros HP Hb HQ.
apply (choare_transfer c b P Q).
exact (choare_conseq Inv P (fun x => Inv x /\ c x = false) Q
  (whileC St ansT A2 GL2 GB2 c b) HP (choare_whileC c b Inv Hb) HQ).
Qed.

End WhileLogic.

(* the while rule, for total correctness *)
Section TotalLogic.

Variable St : Type.
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation TV := truth_CPO.
Local Abbreviation ansU := (const_padm TV).
Local Abbreviation ND := (discrete_DCPO St).
Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL ND ansU) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB ND) GB2).
Local Abbreviation TP := (T12 ccop A2 (ccGL ND ansU) (ccGB ND) GL2 GB2 ND).
Local Abbreviation ST := (GSigT SA GL GB ND).
Local Abbreviation PR := (Compat.itree ST ND).
Local Abbreviation LTS := (GSL SA GL TP).
Local Abbreviation BTS := (GSB SA GB TP).
Local Abbreviation NR := (CallccKGen.NR ND ansU A2 GL2 GB2).
Local Abbreviation X := (EXP_CPO St PR).
Local Abbreviation BD := (discrete_DCPO bool).
Local Abbreviation TB := (Compat.itree ST BD).

(* the interpretation of the other effect, on truth values *)
Variable tauE : forall a : A2, CONT (LTS (inr a)) (NR (BTS (inr a))).

Local Abbreviation evC := (CallccKGen.evC ND ansU A2 GL2 GB2 tauE).
Local Abbreviation evM := (CallccKGen.evM ND ansU A2 GL2 GB2 tauE).

(* weakest preconditions *)
Definition cwp_tot (m : PR) (Q : CONT ND TV) : TV :=
CallccKGen.ev ND ansU A2 GL2 GB2 tauE m Q.

(* a predicate on states, as a postcondition *)
Definition post_tot (Q : St -> Prop) : CONT ND TV :=
@Build_CONT ND TV Q (@from_discrete_cont St TV Q).

(* the rule of consequence *)
Lemma cwp_tot_conseq (m : PR) (Q1 Q2 : CONT ND TV) :
(forall y, fonc Q1 y -> fonc Q2 y) -> cwp_tot m Q1 -> cwp_tot m Q2.
Proof.
intro H.
exact (continuous_implies_monotonic _
  (cont (fonc evC (gof_tree _ _ _ ND m))) Q1 Q2 H).
Qed.

(* the triple [P] f [Q]: from x with P x, f x terminates, in a state with Q *)
Definition choare_tot (P : St -> Prop) (f : St -> PR) (Q : St -> Prop) : Prop :=
forall x, P x -> cwp_tot (f x) (post_tot Q).

(* the rule of consequence, for triples *)
Theorem choare_tot_conseq (P P' Q Q' : St -> Prop) (f : St -> PR) :
(forall x, P' x -> P x) -> choare_tot P f Q -> (forall x, Q x -> Q' x) ->
choare_tot P' f Q'.
Proof.
intros HP H HQ x Hx.
exact (cwp_tot_conseq (f x) (post_tot Q) (post_tot Q') HQ (H x (HP x Hx))).
Qed.

(* f, then g *)
Theorem choare_tot_seq (P R Q : St -> Prop) (f g : St -> PR) :
choare_tot P f R -> choare_tot R g Q ->
choare_tot P (seq St ansU A2 GL2 GB2 f g) Q.
Proof.
intros Hf Hg x Hx. unfold seq.
unfold cwp_tot. rewrite CallccKGen.ev_bind. fold (cwp_tot (f x)).
apply (cwp_tot_conseq (f x) (post_tot R)); [intros y Hy; exact (Hg y Hy) | ].
exact (Hf x Hx).
Qed.

(* weakest preconditions of a test *)
Definition twp_tot (m : TB) (Q : CONT BD TV) : TV :=
fonc (evM BD m : CONT (CONT_DCPO BD TV) TV) Q.

(* the postcondition of a test: A if it returns true, B if false *)
Definition bpost_tot (A B : Prop) : CONT BD TV :=
@Build_CONT BD TV (fun v : bool => if v then A else B)
  (@from_discrete_cont bool TV (fun v : bool => if v then A else B)).

(* from y with P y, the test terminates, with Pt y if true, else Pf y *)
Definition ctest_tot (P : St -> Prop) (t : St -> TB) (Pt Pf : St -> Prop) :
Prop :=
forall y, P y -> twp_tot (t y) (bpost_tot (Pt y) (Pf y)).

(* the interpretation, as weakest preconditions with one state *)
Local Abbreviation op1t := (OneState.op1 TV SA LTS BTS evM).

Lemma cwp_tot_one (m : PR) (Q : CONT ND TV) :
cwp_tot m Q = dowp TV Monad.Iter.U SA LTS BTS op1t ND m (post1 TV ND Q) tt.
Proof.
rewrite (dowp_one TV SA LTS BTS evM ND m Q).
symmetry. exact (CallccKGen.evM_ev_at ND ansU A2 GL2 GB2 tauE m Q).
Qed.

Lemma twp_tot_one (m : TB) (Q : CONT BD TV) :
twp_tot m Q = dowp TV Monad.Iter.U SA LTS BTS op1t BD m (post1 TV BD Q) tt.
Proof.
rewrite (dowp_one TV SA LTS BTS evM BD m Q). reflexivity.
Qed.

(* a variant on states, as a function of the value and the one state *)
Definition mu1 (mu : St -> nat) :
CONT (DSt Monad.Iter.U ND) (discrete_DCPO nat) :=
@Build_CONT (DSt Monad.Iter.U ND) (discrete_DCPO nat) (fun p => mu (fst p))
  (comp_is_continuous (P1 := DSt Monad.Iter.U ND) (P2 := ND)
    (P3 := discrete_DCPO nat) mu fst
    (@from_discrete_cont St (discrete_DCPO nat) mu)
    (fst_is_continuous ND Monad.Iter.U)).

(* the while rule, with a variant mu that decreases at each round *)
Theorem choare_tot_while (t : St -> TB) (b : St -> PR)
(Inv It If : St -> Prop) (mu : St -> nat) :
ctest_tot Inv t It If ->
(forall n, choare_tot (fun x => It x /\ mu x = n) b
   (fun x => Inv x /\ mu x < n)) ->
choare_tot Inv (whileP St ansU A2 GL2 GB2 t b) If.
Proof.
intros Ht Hb x Hx.
assert (E : whileP St ansU A2 GL2 GB2 t b x = whileV ST St t b x)
  by reflexivity.
rewrite E, cwp_tot_one.
refine (thoare_whileV ST St Monad.Iter.U op1t t b (post1 TV ND (post_tot Inv))
  (fun y => post1 TV BD (bpost_tot (It y) (If y)))
  (post1 TV ND (post_tot If)) (mu1 mu) _ _ _ x tt Hx).
- intros y n [] (Hy & Hn). change (mu y = n) in Hn.
  refine (dowp_monotone TV Monad.Iter.U SA LTS BTS op1t BD (t y)
    (post1 TV BD (bpost_tot (It y) (If y))) _ tt _ _).
  + intros (v & []) Hv. split; [exact Hv | ].
    change ((mu y <= n)%nat). rewrite Hn. apply le_n.
  + rewrite <- twp_tot_one. exact (Ht y Hy).
- intros y n [] (Hy & Hn). change (mu y = n) in Hn.
  refine (dowp_monotone TV Monad.Iter.U SA LTS BTS op1t ND (b y)
    (post1 TV ND (post_tot (fun z => Inv z /\ mu z < n))) _ tt _ _).
  + intros (z & []) Hz. exact Hz.
  + rewrite <- cwp_tot_one. exact (Hb n y (conj Hy Hn)).
- intros y [] Hy. exact Hy.
Qed.

(* a triple holds for the loop with the break iff for b1, then the while loop *)
Theorem choare_tot_transfer_mid (t : St -> TB) (b1 b2 : St -> PR)
(P Q : St -> Prop) :
(choare_tot P (midloop St ansU A2 GL2 GB2 t b1 b2) Q <->
 choare_tot P (seq St ansU A2 GL2 GB2 b1
   (whileP St ansU A2 GL2 GB2 t (seq St ansU A2 GL2 GB2 b2 b1))) Q).
Proof.
unfold choare_tot.
split; intros H x Hx.
- unfold cwp_tot.
  rewrite <- (ev_transfer_mid St ansU A2 GL2 GB2 t b1 b2 tauE x).
  exact (H x Hx).
- unfold cwp_tot.
  rewrite (ev_transfer_mid St ansU A2 GL2 GB2 t b1 b2 tauE x).
  exact (H x Hx).
Qed.

(* the rule for the forever loop with the break between b1 and b2 *)
Theorem choare_tot_midloop (t : St -> TB) (b1 b2 : St -> PR)
(P Q Inv It : St -> Prop) (mu : St -> nat) :
choare_tot P b1 Inv -> ctest_tot Inv t It Q ->
(forall n, choare_tot (fun x => It x /\ mu x = n)
   (seq St ansU A2 GL2 GB2 b2 b1) (fun x => Inv x /\ mu x < n)) ->
choare_tot P (midloop St ansU A2 GL2 GB2 t b1 b2) Q.
Proof.
intros H1 Ht H2.
apply (choare_tot_transfer_mid t b1 b2 P Q).
exact (choare_tot_seq P Inv Q b1 _ H1
  (choare_tot_while t (seq St ansU A2 GL2 GB2 b2 b1) Inv It Q mu Ht H2)).
Qed.

(* a test that only computes a boolean *)
Lemma ctest_tot_tst (c : St -> bool) (Inv : St -> Prop) :
ctest_tot Inv (tst St ansU A2 GL2 GB2 c)
  (fun x => Inv x /\ c x = true) (fun x => Inv x /\ c x = false).
Proof.
intros y Hy. unfold twp_tot.
assert (E : evM BD (tst St ansU A2 GL2 GB2 c y) = ret NR BD (c y))
  by exact (@mmor_ret _ _ evM BD (c y)).
rewrite E.
change (fonc (bpost_tot (Inv y /\ c y = true) (Inv y /\ c y = false)) (c y)).
destruct (c y); cbn; split; [exact Hy | reflexivity | exact Hy | reflexivity].
Qed.

(* the while rule, for a boolean test *)
Theorem choare_tot_whileC (c : St -> bool) (b : St -> PR)
(Inv : St -> Prop) (mu : St -> nat) :
(forall n, choare_tot (fun x => (Inv x /\ c x = true) /\ mu x = n) b
   (fun x => Inv x /\ mu x < n)) ->
choare_tot Inv (whileC St ansU A2 GL2 GB2 c b)
  (fun x => Inv x /\ c x = false).
Proof.
intro Hb.
exact (choare_tot_while (tst St ansU A2 GL2 GB2 c) b Inv _ _ mu
  (ctest_tot_tst c Inv) Hb).
Qed.

(* a triple holds for the forever loop with break iff for the while loop *)
Theorem choare_tot_transfer (c : St -> bool) (b : St -> PR)
(P Q : St -> Prop) :
(choare_tot P (brkloop St ansU A2 GL2 GB2 c b) Q <->
 choare_tot P (whileC St ansU A2 GL2 GB2 c b) Q).
Proof.
unfold choare_tot.
split; intros H x Hx.
- unfold cwp_tot.
  rewrite <- (ev_transfer St ansU A2 GL2 GB2 c b tauE x). exact (H x Hx).
- unfold cwp_tot.
  rewrite (ev_transfer St ansU A2 GL2 GB2 c b tauE x). exact (H x Hx).
Qed.

(* the rule for the forever loop with break: transfer, then the while rule *)
Theorem choare_tot_brkloop (c : St -> bool) (b : St -> PR)
(P Q Inv : St -> Prop) (mu : St -> nat) :
(forall x, P x -> Inv x) ->
(forall n, choare_tot (fun x => (Inv x /\ c x = true) /\ mu x = n) b
   (fun x => Inv x /\ mu x < n)) ->
(forall x, Inv x /\ c x = false -> Q x) ->
choare_tot P (brkloop St ansU A2 GL2 GB2 c b) Q.
Proof.
intros HP Hb HQ.
apply (choare_tot_transfer c b P Q).
exact (choare_tot_conseq Inv P (fun x => Inv x /\ c x = false) Q
  (whileC St ansU A2 GL2 GB2 c b) HP (choare_tot_whileC c b Inv mu Hb) HQ).
Qed.

End TotalLogic.
