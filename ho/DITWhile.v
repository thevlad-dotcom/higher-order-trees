From Stdlib Require Import FunctionalExtensionality PropExtensionality.
From Stdlib Require Import Arith Lia.
From Domain Require Import ProdCont.
From Logic Require Import LiberalTruth Truth.
From HO Require Export DITHoare Compat.

Unset Implicit Arguments.

(* while loops that pass a value from a set, for every effect *)
Section VLoop.

Variable F : SIG.
Variable D : Type.

Local Abbreviation ND := (discrete_DCPO D).
Local Abbreviation BD := (discrete_DCPO bool).
Local Abbreviation PR := (Compat.itree F ND).
Local Abbreviation TB := (Compat.itree F BD).
Local Abbreviation X := (EXP_CPO D PR).

(* a function on values, as a continuous function *)
Definition vdC (phi : D -> PR) : CONT ND PR :=
@Build_CONT ND PR phi (@from_discrete_cont D PR phi).

Lemma vdC_continuous : is_continuous (P1 := X) (P2 := CONT_DCPO ND PR) vdC.
Proof.
apply (fonc_enough_for_cont (A := X) (B := ND) (C := PR)).
apply (exp_is_continuous (P := X) (A := ND) (B := PR)).
intro y. exact (apply_exp_cont (A := D) (B := PR) y).
Qed.

(* f, then g *)
Definition vseq (f g : D -> PR) (x : D) : PR := fbind (f x) (vdC g).

Lemma vseq_continuous (f : D -> PR) :
is_continuous (P1 := X) (P2 := X) (vseq f).
Proof.
apply (exp_is_continuous (P := X) (A := D) (B := PR)).
intro x.
exact (comp_is_continuous (P1 := X) (P2 := CONT_DCPO ND PR) (P3 := PR)
  (fun g => fbind (f x) g) vdC (@fbind_is_continuous_snd F ND ND (f x))
  vdC_continuous).
Qed.

Section Test.

Variable t : D -> TB.

(* at y: f if the test returns true, g if it returns false *)
Definition vbranch (f g : D -> PR) (y : D) : CONT BD PR :=
@Build_CONT BD PR (fun v : bool => if v then f y else g y)
  (@from_discrete_cont bool PR (fun v : bool => if v then f y else g y)).

(* one round of the while loop with body b *)
Definition vstep (b : D -> PR) (phi : D -> PR) (x : D) : PR :=
fbind (t x) (vbranch (vseq b phi) (pure F ND) x).

Lemma vstep_continuous (b : D -> PR) :
is_continuous (P1 := X) (P2 := X) (vstep b).
Proof.
apply (exp_is_continuous (P := X) (A := D) (B := PR)).
intro x.
apply (comp_is_continuous (P1 := X) (P2 := CONT_DCPO BD PR) (P3 := PR)
  (fun k => fbind (t x) k) (fun phi => vbranch (vseq b phi) (pure F ND) x)
  (@fbind_is_continuous_snd F BD ND (t x))).
apply (fonc_enough_for_cont (A := X) (B := BD) (C := PR)).
apply (exp_is_continuous (P := X) (A := BD) (B := PR)).
intros [|].
- change (is_continuous (P1 := X) (P2 := PR) (fun phi : X => vseq b phi x)).
  exact (comp_is_continuous (P1 := X) (P2 := X) (P3 := PR)
    (fun f : X => f x) (vseq b) (apply_exp_cont (A := D) (B := PR) x)
    (vseq_continuous b)).
- exact (cst_is_continuous (P1 := X) (P2 := PR) (pure F ND x)).
Qed.

(* the while loop with test t and body b, from x0 *)
Definition whileV (b : D -> PR) (x0 : D) : PR := ffix (X := X) (vstep b) x0.

Lemma whileV_unfold (b : D -> PR) (x0 : D) :
whileV b x0 = vstep b (whileV b) x0.
Proof.
unfold whileV.
exact (f_equal (fun phi : D -> PR => phi x0)
  (eq_sym (ffix_fixpoint_eq (X := X) (vstep b) (vstep_continuous b)))).
Qed.

End Test.

Local Abbreviation A := (sA F).
Local Abbreviation L := (sL F).
Local Abbreviation B := (sB F).
Local Abbreviation FL := (sLf F).
Local Abbreviation FB := (sBf F).
Local Abbreviation LT := liberal_truth_CPO.
Local Abbreviation TT := truth_CPO.

(* the weakest precondition of a while loop is a least fixed point *)
Section VFix.

Variable V : CPO.
Variable St : DCPO.
Variable op : forall a, CONT (L a) (DSN V St (B a)).
Variable t : D -> TB.
Variable b : D -> PR.

Local Abbreviation DS := (DSt St).
Local Abbreviation wp := (dowp V St A FL FB op).
Local Abbreviation W := (CONT_CPO (DS ND) V).

(* two continuous functions equal at every point are equal *)
Lemma cont_eq (E : DCPO) (f g : CONT E V) :
(forall p, fonc f p = fonc g p) -> f = g.
Proof.
intro H. apply (antisym (p := CONT_Poset E V)); intro p; rewrite (H p);
apply refl.
Qed.

(* a function of a value from a set and of a state *)
Definition dpair (I : Type) (f : I -> CONT St V) :
CONT (DS (discrete_DCPO I)) V :=
@Build_CONT (DS (discrete_DCPO I)) V (uncurry (fun i s => fonc (f i) s))
  (uncurry_preserves_cont (A := discrete_DCPO I) (B := St) (C := V)
    (fun i s => fonc (f i) s) (fun i => cont (f i))
    (fun s => @from_discrete_cont I V (fun i => fonc (f i) s))).

(* s => wp m Q s *)
Definition wpc (E : DCPO) (m : Compat.itree F E) (Q : CONT (DS E) V) :
CONT St V :=
@Build_CONT St V (fun s => wp E m Q s)
  (dowp_continuous_state V St A FL FB op E m Q).

(* after the test at x: wp of the body for J if true, Q at x if false *)
Definition bpost (x : D) (J Q : CONT (DS ND) V) : CONT (DS BD) V :=
dpair bool (fun v : bool =>
  wpc ND (if v then b x else pure F ND x) (if v then J else Q)).

Lemma bpost_true (x : D) (J Q : CONT (DS ND) V) (s : St) :
fonc (bpost x J Q) (true, s) = wp ND (b x) J s.
Proof. reflexivity. Qed.

Lemma bpost_false (x : D) (J Q : CONT (DS ND) V) (s : St) :
fonc (bpost x J Q) (false, s) = fonc Q (x, s).
Proof. exact (dowp_ret V St A FL FB op ND x Q s). Qed.

Lemma bpost_mono (x : D) (J J' Q : CONT (DS ND) V) :
(forall p, fonc J p <= fonc J' p) ->
forall p, fonc (bpost x J Q) p <= fonc (bpost x J' Q) p.
Proof.
intros H [[|] s].
- exact (dowp_monotone V St A FL FB op ND (b x) J J' s H).
- apply refl.
Qed.

(* one round of the loop, on functions of the value and the state *)
Definition wstep (Q J : CONT (DS ND) V) : CONT (DS ND) V :=
dpair D (fun x => wpc BD (t x) (bpost x J Q)).

Lemma wstep_apply (Q J : CONT (DS ND) V) (x : D) (s : St) :
fonc (wstep Q J) (x, s) = wp BD (t x) (bpost x J Q) s.
Proof. reflexivity. Qed.

Lemma wstep_mono (Q : CONT (DS ND) V) :
is_monotonic (P1 := W) (P2 := W) (wstep Q).
Proof.
intros J J' H [x s].
exact (dowp_monotone V St A FL FB op BD (t x) (bpost x J Q) (bpost x J' Q) s
  (bpost_mono x J J' Q H)).
Qed.

Lemma wstep_continuous (Q : CONT (DS ND) V) :
is_continuous (P1 := W) (P2 := W) (wstep Q).
Proof.
apply (fonc_enough_for_cont (A := W) (B := DS ND) (C := V)).
apply (exp_is_continuous (P := W) (A := DS ND) (B := V)).
intros [x s].
change (is_continuous (P1 := W) (P2 := V)
  (fun J : W => wp BD (t x) (bpost x J Q) s)).
apply (comp_is_continuous (P1 := W) (P2 := CONT_DCPO (DS BD) V) (P3 := V)
  (fun R => wp BD (t x) R s) (fun J : W => bpost x J Q)
  (dowp_continuous_post V St A FL FB op BD (t x) s)).
apply (fonc_enough_for_cont (A := W) (B := DS BD) (C := V)).
apply (exp_is_continuous (P := W) (A := DS BD) (B := V)).
intros [[|] s'].
- change (is_continuous (P1 := W) (P2 := V) (fun J : W => wp ND (b x) J s')).
  exact (dowp_continuous_post V St A FL FB op ND (b x) s').
- exact (cst_is_continuous (P1 := W) (P2 := V) (wp ND (pure F ND x) Q s')).
Qed.

(* (x, s) => wp (phi x) Q s *)
Definition wpw (Q : CONT (DS ND) V) (phi : D -> PR) : CONT (DS ND) V :=
dbind_post V St A FL FB op ND ND (vdC phi) Q.

Lemma wpw_apply (Q : CONT (DS ND) V) (phi : D -> PR) (x : D) (s : St) :
fonc (wpw Q phi) (x, s) = wp ND (phi x) Q s.
Proof. reflexivity. Qed.

Lemma wpw_bot (Q : CONT (DS ND) V) : wpw Q (bot (c := X)) = bot (c := W).
Proof.
apply cont_eq. intros [x s]. exact (dowp_bot V St A FL FB op ND Q s).
Qed.

Lemma wpw_continuous (Q : CONT (DS ND) V) :
is_continuous (P1 := X) (P2 := W) (wpw Q).
Proof.
apply (fonc_enough_for_cont (A := X) (B := DS ND) (C := V)).
apply (exp_is_continuous (P := X) (A := DS ND) (B := V)).
intros [x s].
change (is_continuous (P1 := X) (P2 := V) (fun phi : X => wp ND (phi x) Q s)).
exact (comp_is_continuous (P1 := X) (P2 := PR) (P3 := V)
  (fun m => wp ND m Q s) (fun phi : X => phi x)
  (dowp_continuous V St A FL FB op ND Q s)
  (apply_exp_cont (A := D) (B := PR) x)).
Qed.

(* one round of the loop on trees is one round on their wp *)
Lemma wpw_vstep (Q : CONT (DS ND) V) (phi : D -> PR) :
wpw Q (vstep t b phi) = wstep Q (wpw Q phi).
Proof.
apply cont_eq. intros [x s].
change (wp ND (fbind (t x) (vbranch (vseq b phi) (pure F ND) x)) Q s =
  wp BD (t x) (bpost x (wpw Q phi) Q) s).
unfold fbind. rewrite dowp_bind. f_equal.
apply cont_eq. intros [[|] s'].
- change (wp ND (fbind (b x) (vdC phi)) Q s' = wp ND (b x) (wpw Q phi) s').
  unfold fbind. rewrite dowp_bind. reflexivity.
- reflexivity.
Qed.

Lemma wpw_whileV_unfold (Q : CONT (DS ND) V) :
wpw Q (whileV t b) = wstep Q (wpw Q (whileV t b)).
Proof.
rewrite <- wpw_vstep. f_equal.
apply functional_extensionality. intro x. apply whileV_unfold.
Qed.

(* the wp of the loop is the least fixed point of one round *)
Theorem wpw_whileV (Q : CONT (DS ND) V) :
wpw Q (whileV t b) = ffix (X := W) (wstep Q).
Proof.
apply (antisym (p := W)).
- change (ord (p := W) (wpw Q (ffix (X := X) (vstep t b)))
    (ffix (X := W) (wstep Q))).
  apply (ffix_ind (X := X) (vstep t b)
    (fun phi : X => ord (p := W) (wpw Q phi) (ffix (X := W) (wstep Q)))).
  + apply continuous_implies_monotonic. apply vstep_continuous.
  + exact (admissible_le (X := X) (Y := W) (wpw Q) (ffix (X := W) (wstep Q))
      (wpw_continuous Q)).
  + rewrite wpw_bot. apply bot_least.
  + intros phi IH. rewrite wpw_vstep.
    apply (trans (p := W) _ _ _ (wstep_mono Q _ _ IH)).
    rewrite (ffix_fixpoint_eq (X := W) (wstep Q) (wstep_continuous Q)).
    apply refl.
- apply (ffix_ind (X := W) (wstep Q)
    (fun J : W => ord (p := W) J (wpw Q (whileV t b)))).
  + apply wstep_mono.
  + exact (admissible_le (X := W) (Y := W) (fun J => J)
      (wpw Q (whileV t b)) (id_is_continuous (P := W))).
  + apply bot_least.
  + intros J IH.
    apply (trans (p := W) _ _ _ (wstep_mono Q _ _ IH)).
    rewrite <- wpw_whileV_unfold. apply refl.
Qed.

Theorem wstep_least_fixpoint (Q : CONT (DS ND) V) :
is_least_fixpoint (X := W) (wstep Q) (ffix (X := W) (wstep Q)).
Proof.
exact (Kleene (A := W) (wstep Q) (wstep_continuous Q)).
Qed.

Theorem wp_whileV (Q : CONT (DS ND) V) (x : D) (s : St) :
wp ND (whileV t b x) Q s = fonc (ffix (X := W) (wstep Q)) (x, s).
Proof.
exact (f_equal (fun c : CONT (DS ND) V => fonc c (x, s)) (wpw_whileV Q)).
Qed.

(* upper bound: J with one round of J below J *)
Theorem whileV_upper (Q J : CONT (DS ND) V) :
(forall x s, wp BD (t x) (bpost x J Q) s <= fonc J (x, s)) ->
forall x s, wp ND (whileV t b x) Q s <= fonc J (x, s).
Proof.
intro H.
assert (HH : ord (p := W) (ffix (X := W) (wstep Q)) J).
{ apply (ffix_ind (X := W) (wstep Q) (fun K : W => ord (p := W) K J)).
  - apply wstep_mono.
  - exact (admissible_le (X := W) (Y := W) (fun K => K) J
      (id_is_continuous (P := W))).
  - apply bot_least.
  - intros K IH.
    apply (trans (p := W) _ _ _ (wstep_mono Q _ _ IH)).
    intros [x s]. exact (H x s). }
intros x s. rewrite wp_whileV. exact (HH (x, s)).
Qed.

(* lower bound: K 0 least, K (n+1) below one round of K n *)
Theorem whileV_lower (Q : CONT (DS ND) V) (K : nat -> CONT (DS ND) V) :
(forall x s, fonc (K 0) (x, s) <= bot) ->
(forall n x s, fonc (K (S n)) (x, s) <= wp BD (t x) (bpost x (K n) Q) s) ->
forall n x s, fonc (K n) (x, s) <= wp ND (whileV t b x) Q s.
Proof.
intros H0 H1.
assert (HH : forall n, ord (p := W) (K n) (wpw Q (whileV t b))).
{ induction n as [|n IH].
  - intros [x s]. exact (trans _ _ _ (H0 x s) (bot_least _)).
  - rewrite wpw_whileV_unfold. intros [x s].
    exact (trans _ _ _ (H1 n x s) (wstep_mono Q _ _ IH (x, s))). }
intros n x s. exact (HH n (x, s)).
Qed.

End VFix.

(* partial correctness *)
Section VPartial.

Variable St : DCPO.
Variable op : forall a, CONT (L a) (DSN LT St (B a)).

Local Abbreviation DS := (DSt St).
Local Abbreviation wp := (dowp LT St A FL FB op).
Local Abbreviation ph := (phoare St A FL FB op).

(* the while rule, with the invariant J: an upper bound *)
Theorem phoare_whileV (t : D -> TB) (b : D -> PR) (J : CONT (DS ND) LT)
(R : D -> CONT (DS BD) LT) (Q : CONT (DS ND) LT) :
(forall x, ph BD (fun s => fonc J (x, s)) (t x) (R x)) ->
(forall x, ph ND (fun s => fonc (R x) (true, s)) (b x) J) ->
(forall x s, fonc (R x) (false, s) -> fonc Q (x, s)) ->
forall x, ph ND (fun s => fonc J (x, s)) (whileV t b x) Q.
Proof.
intros Ht Hb Hf x s Hs.
refine (whileV_upper LT St op t b Q J _ x s Hs).
intros x' s' Hs'.
refine (dowp_monotone LT St A FL FB op BD (t x')
  (bpost LT St op b x' J Q) (R x') s' _ (Ht x' s' Hs')).
intros [[|] s1] H1.
- exact (Hb x' s1 H1).
- rewrite bpost_false. exact (Hf x' s1 H1).
Qed.

End VPartial.

(* the postcondition p => Q p /\ r (g p) *)
Definition gpost (E : DCPO) (Q : CONT E TT)
(g : CONT E (discrete_DCPO nat)) (r : nat -> Prop) : CONT E TT :=
@Build_CONT E TT (fun p => fonc Q p /\ r (fonc g p))
  (and_cont E (fonc Q) (fun p => r (fonc g p)) (cont Q)
    (comp_is_continuous (P1 := E) (P2 := discrete_DCPO nat) (P3 := TT)
      r (fonc g) (@from_discrete_cont nat TT r) (cont g))).

(* total correctness *)
Section VTotal.

Variable St : DCPO.
Variable op : forall a, CONT (L a) (DSN TT St (B a)).

Local Abbreviation DS := (DSt St).
Local Abbreviation wp := (dowp TT St A FL FB op).
Local Abbreviation th := (thoare St A FL FB op).

(* the variant at the value x, as a function of the value and state *)
Definition atx (mu : CONT (DS ND) (discrete_DCPO nat)) (x : D) :
CONT (DS BD) (discrete_DCPO nat) :=
ccomp mu (@Build_CONT (DS BD) (DS ND) (fun p => (x, snd p))
  (pairing_is_continuous (DS BD) ND St (fun _ => x) snd
    (@cst_is_continuous (DS BD) ND x) (snd_is_continuous BD St))).

(* the while rule, with the invariant J and the variant mu: a lower bound *)
Theorem thoare_whileV (t : D -> TB) (b : D -> PR) (J : CONT (DS ND) TT)
(R : D -> CONT (DS BD) TT) (Q : CONT (DS ND) TT)
(mu : CONT (DS ND) (discrete_DCPO nat)) :
(forall x (n : nat),
  th BD (fun s => fonc J (x, s) /\ fonc mu (x, s) = n) (t x)
    (gpost (DS BD) (R x) (atx mu x) (fun k => (k <= n)%nat))) ->
(forall x (n : nat),
  th ND (fun s => fonc (R x) (true, s) /\ fonc mu (x, s) = n) (b x)
    (gpost (DS ND) J mu (fun k => (k < n)%nat))) ->
(forall x s, fonc (R x) (false, s) -> fonc Q (x, s)) ->
forall x, th ND (fun s => fonc J (x, s)) (whileV t b x) Q.
Proof.
intros Ht Hb Hf x s Hs.
pose (K := fun n : nat => gpost (DS ND) J mu (fun k => (k < n)%nat)).
refine (whileV_lower TT St op t b Q K _ _ (S (fonc mu (x, s))) x s
  (conj Hs (Nat.lt_succ_diag_r _))).
- intros x' s' [_ H]. exact (Nat.nlt_0_r _ H).
- intros n x' s' [HJ Hn].
  change ((fonc mu (x', s') < S n)%nat) in Hn.
  refine (dowp_monotone TT St A FL FB op BD (t x')
    (gpost (DS BD) (R x') (atx mu x')
      (fun k => (k <= fonc mu (x', s'))%nat))
    (bpost TT St op b x' (K n) Q) s' _
    (Ht x' (fonc mu (x', s')) s' (conj HJ eq_refl))).
  intros [[|] s1] [H1 H1n].
  + change ((fonc mu (x', s1) <= fonc mu (x', s'))%nat) in H1n.
    refine (dowp_monotone TT St A FL FB op ND (b x')
      (gpost (DS ND) J mu (fun k => (k < fonc mu (x', s1))%nat))
      (K n) s1 _ (Hb x' (fonc mu (x', s1)) s1 (conj H1 eq_refl))).
    intros [y s2] [H2 H2n].
    change ((fonc mu (y, s2) < fonc mu (x', s1))%nat) in H2n.
    split; [exact H2|]. change ((fonc mu (y, s2) < n)%nat). lia.
  + rewrite bpost_false. exact (Hf x' s1 H1).
Qed.

End VTotal.

End VLoop.
