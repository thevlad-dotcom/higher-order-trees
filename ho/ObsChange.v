From Stdlib Require Import FunctionalExtensionality.
From Domain Require Export Oracle.
From Logic Require Import Truth.
From HO Require Export DITWp StateWp Compat.

Unset Implicit Arguments.

Local Abbreviation TV := truth_CPO.

(* from the truth values to a CPO: c if true, the least element if false *)
Section OfTruth.

Variable V : CPO.
Variable c : V.

Definition of_truth (P : TV) : V := if oracle P then c else bot.

Lemma of_truth_true (P : TV) : P -> of_truth P = c.
Proof.
intro H. unfold of_truth. destruct (oracle P) as [_|n]; [reflexivity|].
elim n. exact H.
Qed.

Lemma of_truth_false (P : TV) : ~ P -> of_truth P = bot.
Proof.
intro H. unfold of_truth. destruct (oracle P) as [p|_]; [|reflexivity].
elim H. exact p.
Qed.

Lemma of_truth_strict : of_truth bot = bot.
Proof. apply of_truth_false. intro H. exact H. Qed.

Lemma of_truth_monotonic : is_monotonic (P1 := TV) (P2 := V) of_truth.
Proof.
intros P Q H. destruct (oracle P) as [p|n].
- rewrite (of_truth_true P p), (of_truth_true Q (H p)). apply refl.
- rewrite (of_truth_false P n). apply bot_least.
Qed.

Lemma of_truth_continuous : is_continuous (P1 := TV) (P2 := V) of_truth.
Proof.
rewrite continuous_iff_mono_commutes. split; [exact of_truth_monotonic|].
intros S l Hd Hl. split.
- intros y (P & HP & ->). apply of_truth_monotonic. exact (proj1 Hl P HP).
- intros y Hy. destruct (oracle l) as [p|n].
  + rewrite (is_lub_unique S l (truth_lub S) Hl (truth_lub_is_lub S Hd)) in p.
    destruct p as (P & HP & HPt).
    rewrite (of_truth_true l (proj1 Hl P HP HPt)).
    rewrite <- (of_truth_true P HPt).
    apply Hy. exists P. split; [exact HP|reflexivity].
  + rewrite (of_truth_false l n). apply bot_least.
Qed.

Definition of_truthC : CONT TV V :=
@Build_CONT TV V of_truth of_truth_continuous.

End OfTruth.

(* change of observations along a strict continuous function *)
Section ObsChange.

Variables V V' : CPO.
Variable phi : CONT V V'.
Hypothesis phi_strict : fonc phi bot = bot.
Variable St : DCPO.
Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).
Local Abbreviation T := (ITM A SL SB).
Local Abbreviation DS := (DSt St).

Variable op : forall a, CONT (L a) (DSN V St (B a)).
Variable op' : forall a, CONT (L a) (DSN V' St (B a)).

(* the operations commute with phi *)
Hypothesis op_phi : forall a (u : L a) (Q : CONT (DS (B a)) V) (s : St),
  dstate_wp V' St (B a) (fonc (op' a) u) (ccomp phi Q) s =
  fonc phi (dstate_wp V St (B a) (fonc (op a) u) Q s).

Local Abbreviation wp := (dowp V St A SL SB op).
Local Abbreviation wp' := (dowp V' St A SL SB op').

(* then the weakest preconditions of all trees commute with phi *)
Theorem dowp_obs (D : DCPO) (m : T D) (Q : CONT (DS D) V) (s : St) :
wp' D m (ccomp phi Q) s = fonc phi (wp D m Q s).
Proof.
pose (Y := EXP_DCPO (CONT (DS D) V * St) V').
pose (f := fun (t : IT A SL SB D) (qs : CONT (DS D) V * St) =>
  wp' D t (ccomp phi (fst qs)) (snd qs)).
pose (g := fun (t : IT A SL SB D) (qs : CONT (DS D) V * St) =>
  fonc phi (wp D t (fst qs) (snd qs))).
assert (H : f m = g m).
{ apply (tree_eq_ind A SL SB D Y f g).
  - apply (exp_is_continuous (P := IT A SL SB D)
      (A := (CONT (DS D) V * St)%type) (B := V')).
    intros [Q0 s0].
    exact (dowp_continuous V' St A SL SB op' D (ccomp phi Q0) s0).
  - apply (exp_is_continuous (P := IT A SL SB D)
      (A := (CONT (DS D) V * St)%type) (B := V')).
    intros [Q0 s0].
    exact (comp_is_continuous (P1 := IT A SL SB D) (P2 := V) (P3 := V')
      (fonc phi) (fun t => wp D t Q0 s0) (cont phi)
      (dowp_continuous V St A SL SB op D Q0 s0)).
  - apply functional_extensionality. intros [Q0 s0]. unfold f, g.
    cbn [fst snd]. rewrite !dowp_bot. symmetry. exact phi_strict.
  - intros l k IH.
    apply functional_extensionality. intros [Q0 s0]. unfold f, g.
    cbn [fst snd]. destruct l as ([a|] & v).
    + change (wp' D (vis A SL SB D a v k) (ccomp phi Q0) s0 =
        fonc phi (wp D (vis A SL SB D a v k) Q0 s0)).
      rewrite !dowp_vis_pos. rewrite <- op_phi. f_equal.
      apply CONT_equal. apply functional_extensionality. intros [b s1].
      exact (f_equal (fun h => h (Q0, s1))
        (IH (sg A (fun a => B a) a b) eq_refl)).
    + change (wp' D (NodeC A SL SB D (lret A L D v) k) (ccomp phi Q0) s0 =
        fonc phi (wp D (NodeC A SL SB D (lret A L D v) k) Q0 s0)).
      rewrite (ret_tree_any A SL SB D v k). rewrite !dowp_ret. reflexivity. }
exact (f_equal (fun h => h (Q, s)) H).
Qed.

End ObsChange.

(* the State signature: its generic effects commute with every phi *)
Section StateObs.

Variables V V' : CPO.
Variable phi : CONT V V'.
Hypothesis phi_strict : fonc phi bot = bot.
Variable S : ADM.
Variable X : CPO.

Local Abbreviation St := (ob S X).
Local Abbreviation F := (state_sig S X).
Local Abbreviation DS := (DSt St).

Theorem swp_obs (D : DCPO) (m : itree F D) (Q : CONT (DS D) V) (s : St) :
swp V' S X D m (ccomp phi Q) s = fonc phi (swp V S X D m Q s).
Proof.
apply (dowp_obs V V' phi phi_strict St sname (sLf F) (sBf F)
  (sdop V S X) (sdop V' S X)).
intros [|] u Q0 s0; reflexivity.
Qed.

End StateObs.

(* from total correctness to any observations, through c *)
Section FromTruth.

Variable V : CPO.
Variable c : V.
Variable St : DCPO.
Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).
Local Abbreviation T := (ITM A SL SB).
Local Abbreviation DS := (DSt St).

Variable op : forall a, CONT (L a) (DSN TV St (B a)).
Variable op' : forall a, CONT (L a) (DSN V St (B a)).

Hypothesis op_c : forall a (u : L a) (Q : CONT (DS (B a)) TV) (s : St),
  dstate_wp V St (B a) (fonc (op' a) u) (ccomp (of_truthC V c) Q) s =
  of_truth V c (dstate_wp TV St (B a) (fonc (op a) u) Q s).

(* a postcondition that holds gives the observation c *)
Theorem dowp_of_truth (D : DCPO) (m : T D) (Q : CONT (DS D) TV) (s : St) :
dowp TV St A SL SB op D m Q s ->
dowp V St A SL SB op' D m (ccomp (of_truthC V c) Q) s = c.
Proof.
intro H.
rewrite (dowp_obs TV V (of_truthC V c) (of_truth_strict V c) St A SL SB
  op op' op_c D m Q s).
exact (of_truth_true V c _ H).
Qed.

(* and c is a lower bound for every postcondition above c where Q holds *)
Theorem dowp_of_truth_lower (D : DCPO) (m : T D) (Q : CONT (DS D) TV)
(Q' : CONT (DS D) V) (s : St) :
dowp TV St A SL SB op D m Q s ->
(forall p, fonc Q p -> c <= fonc Q' p) ->
c <= dowp V St A SL SB op' D m Q' s.
Proof.
intros H HQ. rewrite <- (dowp_of_truth D m Q s H).
apply dowp_monotone. intro p.
change (of_truth V c (fonc Q p) <= fonc Q' p).
unfold of_truth. destruct (oracle (fonc Q p)) as [E|_].
- exact (HQ p E).
- apply bot_least.
Qed.

End FromTruth.

(* State: its generic effects commute with the functions from truth *)
Theorem swp_of_truth_lower (V : CPO) (c : V) (S : ADM) (X : CPO) (D : DCPO)
(m : itree (state_sig S X) D) (Q : CONT (DSt (ob S X) D) TV)
(Q' : CONT (DSt (ob S X) D) V) (s : ob S X) :
swp TV S X D m Q s ->
(forall p, fonc Q p -> c <= fonc Q' p) ->
c <= swp V S X D m Q' s.
Proof.
apply (dowp_of_truth_lower V c (ob S X) sname (sLf (state_sig S X))
  (sBf (state_sig S X)) (sdop TV S X) (sdop V S X)).
intros [|] u Q0 s0; reflexivity.
Qed.
