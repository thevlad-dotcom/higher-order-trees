From Stdlib Require Import Classical ProofIrrelevance.
From HO Require Export SigmaSum.

(* continuous functions into and out of a sum *)
Section SumCont.

Variable A : Type.
Variable L : A -> DCPO.

Lemma sg_continuous (a : A) :
is_continuous (P1 := L a) (P2 := SG_DCPO A L) (sg A L a).
Proof.
apply mono_commutes_implies_continuous; [apply sg_mono|].
intros S s Hd Hl. split.
- intros y (x & Hx & Hy). subst. apply sg_le_same. now apply (proj1 Hl).
- intros w Hw.
  assert (Hne := proj1 Hd). apply not_empty_member in Hne.
  destruct Hne as (x0 & Hx0).
  destruct (sg_le_inv_l A L a x0 w
    (Hw _ (ex_intro _ x0 (conj Hx0 eq_refl)))) as (y & Hy & _). subst w.
  apply sg_le_same. apply (proj2 Hl). intros x Hx.
  apply (sg_le_same A L a). exact (Hw _ (ex_intro _ x (conj Hx eq_refl))).
Qed.

Variable Y : DCPO.
Variable f : SG A L -> Y.
Hypothesis f_cont : forall a,
  is_continuous (P1 := L a) (P2 := Y) (fun x => f (sg A L a x)).

Lemma sg_case_mono : is_monotonic (P1 := SG_Poset A L) (P2 := Y) f.
Proof.
intros (a & x) q H.
destruct (sg_le_inv_l A L a x q H) as (y & Hq & Hxy). subst q.
exact (continuous_implies_monotonic _ (f_cont a) x y Hxy).
Qed.

(* a function that is continuous on each summand is continuous *)
Lemma sg_case_continuous :
is_continuous (P1 := SG_DCPO A L) (P2 := Y) f.
Proof.
apply mono_commutes_implies_continuous; [exact sg_case_mono|].
intros S (a & z) Hd Hl. split.
- intros y (p & Hp & Hy). subst. apply sg_case_mono. now apply (proj1 Hl).
- intros w Hw.
  assert (Hne := proj1 Hd). apply not_empty_member in Hne.
  destruct Hne as (p0 & Hp0).
  destruct (sg_le_inv_r A L p0 a z (proj1 Hl p0 Hp0)) as (x0 & Hx0 & _).
  subst p0.
  assert (Hds := slice_directed A L S a x0 Hd Hp0).
  assert (Hls := slice_is_lub A L S a z Hl).
  assert (Hx := continuous_implies_commutes_with_lub _ (f_cont a)
    _ _ Hds Hls).
  apply (proj2 Hx). intros y (x & Hx' & Hy). subst.
  apply Hw. now exists (sg A L a x).
Qed.

End SumCont.

(* a family of continuous functions, on the sums of the two families *)
Section SgMap.

Variable I : Type.
Variables X X' : I -> DCPO.
Variable f : forall i, CONT (X i) (X' i).

Definition sgmap_fun (p : SG I X) : SG I X' :=
sg I X' (projT1 p) (fonc (f (projT1 p)) (projT2 p)).

Lemma sgmap_continuous :
is_continuous (P1 := SG_DCPO I X) (P2 := SG_DCPO I X') sgmap_fun.
Proof.
apply (sg_case_continuous I X (SG_DCPO I X') sgmap_fun).
intro i.
exact (comp_is_continuous (P1 := X i) (P2 := X' i) (P3 := SG_DCPO I X')
  (sg I X' i) (fonc (f i)) (sg_continuous I X' i) (cont (f i))).
Qed.

Definition sgmap : CONT (SG_DCPO I X) (SG_DCPO I X') :=
@Build_CONT (SG_DCPO I X) (SG_DCPO I X') sgmap_fun sgmap_continuous.

End SgMap.

(* the binary sum as the sum of a family indexed by bool: its elements *)
Section Sum2.

Variable L : bool -> DCPO.

(* the left and right injections *)
Definition sinl (x : L true) : SG bool L := existT _ true x.
Definition sinr (y : L false) : SG bool L := existT _ false y.

Lemma sum2_cases (p : SG bool L) :
(exists x, p = sinl x) \/ (exists y, p = sinr y).
Proof.
destruct p as ([ | ] & x); [left | right]; now exists x.
Qed.

Lemma sinl_le (x x' : L true) :
ord (p := SG_DCPO bool L) (sinl x) (sinl x') <-> x <= x'.
Proof.
exact (sg_le_same bool L true x x').
Qed.

Lemma sinr_le (y y' : L false) :
ord (p := SG_DCPO bool L) (sinr y) (sinr y') <-> y <= y'.
Proof.
exact (sg_le_same bool L false y y').
Qed.

Lemma sinl_not_le_sinr (x : L true) (y : L false) :
~ ord (p := SG_DCPO bool L) (sinl x) (sinr y).
Proof.
intros (e & _). discriminate e.
Qed.

Lemma sinr_not_le_sinl (y : L false) (x : L true) :
~ ord (p := SG_DCPO bool L) (sinr y) (sinl x).
Proof.
intros (e & _). discriminate e.
Qed.

Lemma sinl_le_inv (x : L true) (p : SG bool L) :
ord (p := SG_DCPO bool L) (sinl x) p -> exists x', p = sinl x' /\ x <= x'.
Proof.
exact (sg_le_inv_l bool L true x p).
Qed.

Lemma sinr_le_inv (y : L false) (p : SG bool L) :
ord (p := SG_DCPO bool L) (sinr y) p -> exists y', p = sinr y' /\ y <= y'.
Proof.
exact (sg_le_inv_l bool L false y p).
Qed.

Lemma sinl_inj (x x' : L true) : sinl x = sinl x' -> x = x'.
Proof.
intro H. apply antisym; apply sinl_le; rewrite H; apply refl.
Qed.

Lemma sinr_inj (y y' : L false) : sinr y = sinr y' -> y = y'.
Proof.
intro H. apply antisym; apply sinr_le; rewrite H; apply refl.
Qed.

Lemma sinl_is_continuous :
is_continuous (P1 := L true) (P2 := SG_DCPO bool L) sinl.
Proof.
exact (sg_continuous bool L true).
Qed.

Lemma sinr_is_continuous :
is_continuous (P1 := L false) (P2 := SG_DCPO bool L) sinr.
Proof.
exact (sg_continuous bool L false).
Qed.

Definition sinlC : CONT (L true) (SG_DCPO bool L) :=
@Build_CONT (L true) (SG_DCPO bool L) sinl sinl_is_continuous.

Definition sinrC : CONT (L false) (SG_DCPO bool L) :=
@Build_CONT (L false) (SG_DCPO bool L) sinr sinr_is_continuous.

(* the injections commute with lubs of directed sets *)
Lemma sinl_lub (S : Setof (L true)) (Hd : is_directed S) :
is_lub (P := SG_DCPO bool L) (fmap S sinl) (sinl (lub S Hd)).
Proof.
apply (continuous_implies_commutes_with_lub _ sinl_is_continuous _ _ Hd).
apply lub_is_lub.
Qed.

Lemma sinr_lub (S : Setof (L false)) (Hd : is_directed S) :
is_lub (P := SG_DCPO bool L) (fmap S sinr) (sinr (lub S Hd)).
Proof.
apply (continuous_implies_commutes_with_lub _ sinr_is_continuous _ _ Hd).
apply lub_is_lub.
Qed.

(* case analysis: f on the left summand, g on the right one *)
Definition scase (Z : Type) (f : L true -> Z) (g : L false -> Z)
(p : SG bool L) : Z :=
match p with
| existT _ true x => f x
| existT _ false y => g y
end.

Variable Y : DCPO.
Variable f : L true -> Y.
Variable g : L false -> Y.

Lemma scase_sinl (x : L true) : scase Y f g (sinl x) = f x.
Proof. reflexivity. Qed.

Lemma scase_sinr (y : L false) : scase Y f g (sinr y) = g y.
Proof. reflexivity. Qed.

Lemma scase_is_continuous :
is_continuous (P1 := L true) (P2 := Y) f ->
is_continuous (P1 := L false) (P2 := Y) g ->
is_continuous (P1 := SG_DCPO bool L) (P2 := Y) (scase Y f g).
Proof.
intros Hf Hg. apply (sg_case_continuous bool L Y (scase Y f g)).
intros [ | ]; [exact Hf | exact Hg].
Qed.

End Sum2.

(* the copairing of two continuous functions *)
Definition scaseC (L : bool -> DCPO) (Y : DCPO) (f : CONT (L true) Y)
(g : CONT (L false) Y) : CONT (SG_DCPO bool L) Y :=
@Build_CONT (SG_DCPO bool L) Y (scase L Y (fonc f) (fonc g))
  (scase_is_continuous L Y (fonc f) (fonc g) (cont f) (cont g)).
