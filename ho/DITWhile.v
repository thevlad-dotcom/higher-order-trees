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

(* partial correctness *)
Section VPartial.

Variable St : DCPO.
Variable op : forall a, CONT (L a) (DSN LT St (B a)).

Local Abbreviation DS := (DSt St).
Local Abbreviation wp := (dowp LT St A FL FB op).
Local Abbreviation ph := (phoare St A FL FB op).

(* the while rule, with the invariant J *)
Theorem phoare_whileV (t : D -> TB) (b : D -> PR) (J : CONT (DS ND) LT)
(R : D -> CONT (DS BD) LT) (Q : CONT (DS ND) LT) :
(forall x, ph BD (fun s => fonc J (x, s)) (t x) (R x)) ->
(forall x, ph ND (fun s => fonc (R x) (true, s)) (b x) J) ->
(forall x s, fonc (R x) (false, s) -> fonc Q (x, s)) ->
forall x, ph ND (fun s => fonc J (x, s)) (whileV t b x) Q.
Proof.
intros Ht Hb Hf.
assert (H : forall x s, fonc J (x, s) ->
  wp ND (ffix (X := X) (vstep t b) x) Q s).
{ apply (ffix_ind (X := X) (vstep t b)
    (fun phi : X => forall x s, fonc J (x, s) -> wp ND (phi x) Q s)).
  - apply continuous_implies_monotonic. apply vstep_continuous.
  - apply (admissible_forall (X := X)
      (fun x (phi : X) => forall s, fonc J (x, s) -> wp ND (phi x) Q s)).
    intro x.
    apply (admissible_forall (X := X)
      (fun s (phi : X) => fonc J (x, s) -> wp ND (phi x) Q s)).
    intro s.
    apply (admissible_forall (X := X)
      (fun (_ : fonc J (x, s)) (phi : X) => wp ND (phi x) Q s)).
    intros _.
    exact (lt_admissible X (fun phi : X => wp ND (phi x) Q s)
      (comp_is_continuous (P1 := X) (P2 := PR) (P3 := LT)
        (fun m => wp ND m Q s) (fun phi : X => phi x)
        (dowp_continuous LT St A FL FB op ND Q s)
        (apply_exp_cont (A := D) (B := PR) x))).
  - intros x s _. change (wp ND bot Q s).
    rewrite dowp_bot. exact Logic.I.
  - intros phi IH x s Hs.
    change (wp ND (fbind (t x) (vbranch (vseq b phi) (pure F ND) x)) Q s).
    refine (phoare_bind St A FL FB op BD ND (fun s' => fonc J (x, s')) (t x)
      (vbranch (vseq b phi) (pure F ND) x) (R x) Q (Ht x) _ s Hs).
    intros [|].
    + intros s1 Hs1.
      change (wp ND (fbind (b x) (vdC phi)) Q s1).
      refine (phoare_bind St A FL FB op ND ND
        (fun s' => fonc (R x) (true, s')) (b x) (vdC phi) J Q (Hb x) _
        s1 Hs1).
      intros y s2 Hs2. exact (IH y s2 Hs2).
    + intros s1 Hs1.
      change (wp ND (ret_tree A FL FB ND x) Q s1).
      rewrite dowp_ret. exact (Hf x s1 Hs1). }
intros x s Hs. exact (H x s Hs).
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

(* the while rule, with the invariant J and the variant mu *)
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
intros Ht Hb Hf.
assert (H : forall (n : nat) x s, fonc mu (x, s) = n -> fonc J (x, s) ->
  wp ND (whileV t b x) Q s).
{ intro n. induction n as [n IH] using lt_wf_ind. intros x s Hn Hs.
  rewrite whileV_unfold.
  change (wp ND (fbind (t x) (vbranch (vseq b (whileV t b)) (pure F ND) x))
    Q s).
  refine (thoare_bind St A FL FB op BD ND
    (fun s' => fonc J (x, s') /\ fonc mu (x, s') = n) (t x)
    (vbranch (vseq b (whileV t b)) (pure F ND) x)
    (gpost (DS BD) (R x) (atx mu x) (fun k => (k <= n)%nat)) Q
    (Ht x n) _ s (conj Hs Hn)).
  intros [|].
  - intros s1 (H1 & H1n).
    change ((fonc mu (x, s1) <= n)%nat) in H1n.
    change (wp ND (fbind (b x) (vdC (whileV t b))) Q s1).
    refine (thoare_bind St A FL FB op ND ND
      (fun s' => fonc (R x) (true, s') /\ fonc mu (x, s') = fonc mu (x, s1))
      (b x) (vdC (whileV t b))
      (gpost (DS ND) J mu (fun k => (k < fonc mu (x, s1))%nat)) Q
      (Hb x (fonc mu (x, s1))) _ s1 (conj H1 eq_refl)).
    intros y s2 (H2 & H2n).
    change ((fonc mu (y, s2) < fonc mu (x, s1))%nat) in H2n.
    exact (IH (fonc mu (y, s2)) ltac:(lia) y s2 eq_refl H2).
  - intros s1 (H1 & _).
    change (wp ND (ret_tree A FL FB ND x) Q s1).
    rewrite dowp_ret. exact (Hf x s1 H1). }
intros x s Hs. exact (H _ x s eq_refl Hs).
Qed.

End VTotal.

End VLoop.
