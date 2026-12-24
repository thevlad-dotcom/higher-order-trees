From Stdlib Require Import FunctionalExtensionality PropExtensionality.
From Stdlib Require Import Arith Lia.
From Domain Require Import ProdCont.
From Logic Require Import LiberalTruth Truth.
From HO Require Export DITWp.

Unset Implicit Arguments.

(* Hoare triples for the trees, for every effect *)
Section DITHoare.

Variable St : DCPO.
Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).

Local Coercion cont_fun : CONT >-> Funclass.
Local Abbreviation T := (ITM A SL SB).
Local Abbreviation DS := (DSt St).
Local Abbreviation U := Monad.Iter.U.
Local Abbreviation B2 := Monad.Iter.B2.
Local Abbreviation LT := liberal_truth_CPO.
Local Abbreviation TT := truth_CPO.

(* the postcondition (u, s) => R (false, s) *)
Definition fpost (V : CPO) (R : CONT (DS B2) V) : CONT (DS U) V :=
@Build_CONT (DS U) V (fun p => fonc R (false, snd p))
  (comp_is_continuous (P1 := DS U) (P2 := DS B2) (P3 := V)
    (fonc R) (fun p => (false, snd p)) (cont R)
    (pairing_is_continuous (DS U) B2 St (fun _ => false) snd
      (@cst_is_continuous (DS U) B2 false) (snd_is_continuous U St))).

(* a proposition that holds on a directed set holds on its lub *)
Lemma lt_admissible (Y : DCPO) (h : Y -> LT) :
is_continuous (P1 := Y) (P2 := LT) h -> admissible (X := Y) (fun y => h y).
Proof.
intros Hh S Hd H. cbv beta.
destruct (Hh S Hd) as (Hd' & E). rewrite E.
intros P (y & Hy & ->). exact (H y Hy).
Qed.

(* the conjunction of two continuous truth values is continuous *)
Lemma and_cont (Y : DCPO) (f g : Y -> TT) :
is_continuous (P1 := Y) (P2 := TT) f ->
is_continuous (P1 := Y) (P2 := TT) g ->
is_continuous (P1 := Y) (P2 := TT) (fun y => f y /\ g y).
Proof.
intros Hf Hg.
assert (Hm : is_monotonic (P1 := Y) (P2 := TT) (fun y => f y /\ g y)).
{ intros x y Hle (H1 & H2). split.
  - exact (continuous_implies_monotonic f Hf x y Hle H1).
  - exact (continuous_implies_monotonic g Hg x y Hle H2). }
intros S Hd.
exists (monotonic_directed S _ Hm Hd).
destruct (Hf S Hd) as (Hdf & Ef). destruct (Hg S Hd) as (Hdg & Eg).
cbv beta. rewrite Ef, Eg. cbn.
pose proof Hd as (_ & Hex).
apply propositional_extensionality. split.
- intros ((P1 & (y1 & Hy1 & ->) & H1) & (P2 & (y2 & Hy2 & ->) & H2)).
  destruct (Hex y1 y2 Hy1 Hy2) as (z & Hz & H1z & H2z).
  exists (f z /\ g z). split; [exists z; split; [exact Hz | reflexivity] | ].
  split.
  + exact (continuous_implies_monotonic f Hf y1 z H1z H1).
  + exact (continuous_implies_monotonic g Hg y2 z H2z H2).
- intros (P & (y & Hy & ->) & (H1 & H2)). split.
  + exists (f y). split; [exists y; split; [exact Hy | reflexivity] | exact H1].
  + exists (g y). split; [exists y; split; [exact Hy | reflexivity] | exact H2].
Qed.

(* partial correctness *)
Section Partial.

Variable op : forall a, CONT (L a) (DSN LT St (B a)).

Local Abbreviation wp := (dowp LT St A SL SB op).

(* {P} m {Q}: if m terminates from s with P s, it ends in Q *)
Definition phoare (D : DCPO) (P : St -> Prop) (m : T D)
(Q : CONT (DS D) LT) : Prop :=
forall s, P s -> wp D m Q s.

Theorem phoare_conseq (D : DCPO) (P P' : St -> Prop) (m : T D)
(Q Q' : CONT (DS D) LT) :
(forall s, P' s -> P s) -> phoare D P m Q ->
(forall p, fonc Q p -> fonc Q' p) -> phoare D P' m Q'.
Proof.
intros HP H HQ s Hs.
exact (dowp_monotone LT St A SL SB op D m Q' Q s HQ (H s (HP s Hs))).
Qed.

Theorem phoare_ret (D : DCPO) (x : D) (Q : CONT (DS D) LT) :
phoare D (fun s => fonc Q (x, s)) (ret T D x) Q.
Proof.
intros s Hs. change (wp D (ret_tree A SL SB D x) Q s).
rewrite dowp_ret. exact Hs.
Qed.

Theorem phoare_op (a : A) (u : L a) (Q : CONT (DS (B a)) LT) :
phoare (B a) (fun s => dstate_wp LT St (B a) (fonc (op a) u) Q s)
  (trigger A SL SB a u) Q.
Proof.
intros s Hs. rewrite dowp_trigger. exact Hs.
Qed.

Theorem phoare_bind (D E : DCPO) (P : St -> Prop) (m : T D)
(k : CONT D (T E)) (R : CONT (DS D) LT) (Q : CONT (DS E) LT) :
phoare D P m R ->
(forall x, phoare E (fun s => fonc R (x, s)) (fonc k x) Q) ->
phoare E P (bind T D E m k) Q.
Proof.
intros Hm Hk s Hs.
change (wp E (bindC A SL SB D E k m) Q s). rewrite dowp_bind.
refine (dowp_monotone LT St A SL SB op D m _ R s _ (Hm s Hs)).
intros (x & s') H. exact (Hk x s' H).
Qed.

Theorem phoare_if (E : DCPO) (P : St -> Prop) (c : T B2) (t e : T E)
(R : CONT (DS B2) LT) (Q : CONT (DS E) LT) :
phoare B2 P c R -> phoare E (fun s => fonc R (true, s)) t Q ->
phoare E (fun s => fonc R (false, s)) e Q ->
phoare E P (@mif T E c t e) Q.
Proof.
intros Hc Ht He. unfold mif.
apply (phoare_bind B2 E P c _ R Q Hc).
intros [|]; [exact Ht | exact He].
Qed.

(* the while rule, with the invariant J *)
Theorem phoare_while (c : T B2) (b : T U) (J : CONT (DS U) LT)
(R : CONT (DS B2) LT) :
phoare B2 (fun s => fonc J (tt, s)) c R ->
phoare U (fun s => fonc R (true, s)) b J ->
phoare U (fun s => fonc J (tt, s)) (@while T c b) (fpost LT R).
Proof.
intros Hc Hb. unfold while, iter.
apply (ffix_ind (X := T U) (@iterF T U (@while_step T c b))
  (fun w => phoare U (fun s => fonc J (tt, s)) w (fpost LT R))).
- apply iterF_is_monotonic.
- unfold phoare.
  apply (admissible_forall (X := T U)
    (fun s w => fonc J (tt, s) -> wp U w (fpost LT R) s)).
  intro s.
  apply (admissible_forall (X := T U)
    (fun (_ : fonc J (tt, s)) w => wp U w (fpost LT R) s)).
  intros _.
  exact (lt_admissible (T U) (fun w => wp U w (fpost LT R) s)
    (dowp_continuous LT St A SL SB op U (fpost LT R) s)).
- intros s _. change (wp U bot (fpost LT R) s).
  rewrite dowp_bot. exact Logic.I.
- intros w IH. unfold iterF. rewrite while_step_bind.
  apply (phoare_if U _ c _ _ R _ Hc).
  + unfold mseq. apply (phoare_bind U U _ b _ J _ Hb).
    intros []. exact IH.
  + intros s Hs. change (wp U (ret_tree A SL SB U tt) (fpost LT R) s).
    rewrite dowp_ret. exact Hs.
Qed.

End Partial.

(* the postcondition p => Q p /\ r (mu (snd p)) *)
Definition vpost (D : DCPO) (Q : CONT (DS D) TT)
(mu : CONT St (discrete_DCPO nat)) (r : nat -> Prop) : CONT (DS D) TT :=
@Build_CONT (DS D) TT (fun p => fonc Q p /\ r (fonc mu (snd p)))
  (and_cont (DS D) (fonc Q) (fun p => r (fonc mu (snd p))) (cont Q)
    (comp_is_continuous (P1 := DS D) (P2 := St) (P3 := TT)
      (fun s => r (fonc mu s)) snd
      (comp_is_continuous (P1 := St) (P2 := discrete_DCPO nat) (P3 := TT)
        r (fonc mu) (@from_discrete_cont nat TT r) (cont mu))
      (snd_is_continuous D St))).

(* total correctness *)
Section Total.

Variable op : forall a, CONT (L a) (DSN TT St (B a)).

Local Abbreviation wp := (dowp TT St A SL SB op).

(* [P] m [Q]: from s with P s, m terminates, and ends in Q *)
Definition thoare (D : DCPO) (P : St -> Prop) (m : T D)
(Q : CONT (DS D) TT) : Prop :=
forall s, P s -> wp D m Q s.

Theorem thoare_conseq (D : DCPO) (P P' : St -> Prop) (m : T D)
(Q Q' : CONT (DS D) TT) :
(forall s, P' s -> P s) -> thoare D P m Q ->
(forall p, fonc Q p -> fonc Q' p) -> thoare D P' m Q'.
Proof.
intros HP H HQ s Hs.
exact (dowp_monotone TT St A SL SB op D m Q Q' s HQ (H s (HP s Hs))).
Qed.

Theorem thoare_ret (D : DCPO) (x : D) (Q : CONT (DS D) TT) :
thoare D (fun s => fonc Q (x, s)) (ret T D x) Q.
Proof.
intros s Hs. change (wp D (ret_tree A SL SB D x) Q s).
rewrite dowp_ret. exact Hs.
Qed.

Theorem thoare_op (a : A) (u : L a) (Q : CONT (DS (B a)) TT) :
thoare (B a) (fun s => dstate_wp TT St (B a) (fonc (op a) u) Q s)
  (trigger A SL SB a u) Q.
Proof.
intros s Hs. rewrite dowp_trigger. exact Hs.
Qed.

Theorem thoare_bind (D E : DCPO) (P : St -> Prop) (m : T D)
(k : CONT D (T E)) (R : CONT (DS D) TT) (Q : CONT (DS E) TT) :
thoare D P m R ->
(forall x, thoare E (fun s => fonc R (x, s)) (fonc k x) Q) ->
thoare E P (bind T D E m k) Q.
Proof.
intros Hm Hk s Hs.
change (wp E (bindC A SL SB D E k m) Q s). rewrite dowp_bind.
refine (dowp_monotone TT St A SL SB op D m R _ s _ (Hm s Hs)).
intros (x & s') H. exact (Hk x s' H).
Qed.

Theorem thoare_if (E : DCPO) (P : St -> Prop) (c : T B2) (t e : T E)
(R : CONT (DS B2) TT) (Q : CONT (DS E) TT) :
thoare B2 P c R -> thoare E (fun s => fonc R (true, s)) t Q ->
thoare E (fun s => fonc R (false, s)) e Q ->
thoare E P (@mif T E c t e) Q.
Proof.
intros Hc Ht He. unfold mif.
apply (thoare_bind B2 E P c _ R Q Hc).
intros [|]; [exact Ht | exact He].
Qed.

(* the while rule, with the invariant J and the variant mu *)
Theorem thoare_while (c : T B2) (b : T U) (J : CONT (DS U) TT)
(R : CONT (DS B2) TT) (mu : CONT St (discrete_DCPO nat)) :
(forall n : nat, thoare B2 (fun s => fonc J (tt, s) /\ fonc mu s = n) c
   (vpost B2 R mu (fun k => (k <= n)%nat))) ->
(forall n : nat, thoare U (fun s => fonc R (true, s) /\ fonc mu s = n) b
   (vpost U J mu (fun k => (k < n)%nat))) ->
thoare U (fun s => fonc J (tt, s)) (@while T c b) (fpost TT R).
Proof.
intros Hc Hb.
assert (H : forall (n : nat) s, fonc mu s = n -> fonc J (tt, s) ->
  wp U (@while T c b) (fpost TT R) s).
{ intro n. induction n as [n IH] using lt_wf_ind. intros s Hn Hs.
  rewrite (@while_fixpoint T c b).
  refine (thoare_if U (fun s' => fonc J (tt, s') /\ fonc mu s' = n) c _ _
    (vpost B2 R mu (fun k => (k <= n)%nat)) _ (Hc n) _ _ s (conj Hs Hn)).
  - intros s1 (H1 & H1n). cbn in H1n. unfold mseq.
    refine (thoare_bind U U
      (fun s' => fonc R (true, s') /\ fonc mu s' = fonc mu s1) b _
      (vpost U J mu (fun k => (k < fonc mu s1)%nat)) _ (Hb (fonc mu s1)) _
      s1 (conj H1 eq_refl)).
    intros [] s2 (H2 & H2n). cbn in H2n.
    exact (IH (fonc mu s2) ltac:(lia) s2 eq_refl H2).
  - intros s1 (H1 & _). change (wp U (ret_tree A SL SB U tt) (fpost TT R) s1).
    rewrite dowp_ret. exact H1. }
intros s Hs. exact (H _ s eq_refl Hs).
Qed.

End Total.

End DITHoare.
