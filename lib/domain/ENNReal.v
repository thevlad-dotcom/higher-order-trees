From Stdlib Require Export Reals ProofIrrelevance FunctionalExtensionality Lra.
From Domain Require Export CPO Product.

Global Set Implicit Arguments.
Global Obligation Tactic := idtac.
Local Open Scope R_scope.

Record NNReal : Type := {
  nn_val :> R;
  nn_nonneg : 0 <= nn_val
}.

Lemma nnreal_equal (x y : NNReal) : nn_val x = nn_val y -> x = y.
Proof.
  destruct x as [x Hx], y as [y Hy]; cbn; intro H; subst.
  f_equal; apply proof_irrelevance.
Qed.

Inductive ENNReal : Type :=
| er_fin : NNReal -> ENNReal
| er_inf : ENNReal.

Definition er_zero : ENNReal := er_fin {| nn_val := 0; nn_nonneg := Rle_refl 0 |}.

Definition er_le (x y : ENNReal) : Prop :=
  match x, y with
  | er_fin a, er_fin b => nn_val a <= nn_val b
  | er_fin _, er_inf => True
  | er_inf, er_fin _ => False
  | er_inf, er_inf => True
  end.

Lemma er_le_refl : forall x, er_le x x.
Proof. intros [a|]; cbn; auto using Rle_refl. Qed.

Lemma er_le_trans : forall x y z, er_le x y -> er_le y z -> er_le x z.
Proof.
  intros [a|] [b|] [c|]; cbn; auto; try contradiction.
  eapply Rle_trans; eauto.
Qed.

Lemma er_le_antisym : forall x y, er_le x y -> er_le y x -> x = y.
Proof.
  intros [a|] [b|]; cbn; intros Hxy Hyx; try contradiction; auto.
  f_equal. apply nnreal_equal. now apply Rle_antisym.
Qed.

Program Definition ENNReal_Poset : Poset := {|
  carrier := ENNReal;
  ord := er_le;
  refl := er_le_refl;
  trans := er_le_trans;
  antisym := er_le_antisym
|}.

Definition er_finite_values (S : Setof ENNReal) : Setof R :=
  fun r => exists (Hr : 0 <= r), member S (er_fin {| nn_val := r; nn_nonneg := Hr |}).

Definition er_has_inf (S : Setof ENNReal) : Prop := member S er_inf.

Definition er_finite_bounded (S : Setof ENNReal) : Prop :=
  exists b : R, forall r, member (er_finite_values S) r -> r <= b.

Program Definition er_real_sup
  (S : Setof ENNReal)
  (Hne : ~ is_empty (er_finite_values S))
  (Hb : er_finite_bounded S) : R :=
  proj1_sig (completeness (er_finite_values S) _ _).
Next Obligation.
  intros S Hne [b Hb]. exists b. exact Hb.
Qed.
Next Obligation.
  intros S Hne Hb. rewrite not_empty_member in Hne. exact Hne.
Qed.

Lemma er_real_sup_nonneg
  (S : Setof ENNReal)
  (Hne : ~ is_empty (er_finite_values S))
  (Hb : er_finite_bounded S) :
  0 <= er_real_sup Hne Hb.
Proof.
  unfold er_real_sup.
  destruct completeness as [m [Hu Hmin]]. cbn.
  rewrite not_empty_member in Hne.
  destruct Hne as [r [Hr0 Hmem]].
  eapply Rle_trans; [exact Hr0|].
  apply Hu. exists Hr0. exact Hmem.
Qed.


Lemma er_real_sup_upper
  (S : Setof ENNReal)
  (Hne : ~ is_empty (er_finite_values S))
  (Hb : er_finite_bounded S)
  (r : R) :
  member (er_finite_values S) r -> r <= er_real_sup Hne Hb.
Proof.
  unfold er_real_sup.
  destruct completeness as [m [Hu Hmin]]. cbn.
  exact (Hu r).
Qed.

Lemma er_real_sup_least
  (S : Setof ENNReal)
  (Hne : ~ is_empty (er_finite_values S))
  (Hb : er_finite_bounded S)
  (b : R) :
  (forall r, member (er_finite_values S) r -> r <= b) ->
  er_real_sup Hne Hb <= b.
Proof.
  unfold er_real_sup.
  destruct completeness as [m [Hu Hmin]]. cbn.
  exact (Hmin b).
Qed.

Lemma er_finite_values_nonempty
  (S : Setof ENNReal)
  (Hne : ~ is_empty S)
  (Hnoinf : ~ er_has_inf S) :
  ~ is_empty (er_finite_values S).
Proof.
  apply (proj2 (not_empty_member _)).
  apply (proj1 (not_empty_member _)) in Hne.
  destruct Hne as [x Hx].
  destruct x as [[r Hr]|].
  - exists r. exists Hr. exact Hx.
  - exfalso. apply Hnoinf. exact Hx.
Qed.

Definition er_lub (S : Setof ENNReal) : ENNReal :=
  match oracle (is_empty S) with
  | left _ => er_zero
  | right Hne =>
      match oracle (er_has_inf S) with
      | left _ => er_inf
      | right Hnoinf =>
          match oracle (er_finite_bounded S) with
          | left Hb =>
              er_fin {| nn_val := er_real_sup (er_finite_values_nonempty Hne Hnoinf) Hb;
                        nn_nonneg := er_real_sup_nonneg (er_finite_values_nonempty Hne Hnoinf) Hb |}
          | right _ => er_inf
          end
      end
  end.

Lemma er_fin_le_inf (a : NNReal) : er_le (er_fin a) er_inf.
Proof. exact I. Qed.

Lemma er_zero_least (x : ENNReal) : er_le er_zero x.
Proof.
  destruct x as [[r Hr]|]; cbn; auto.
Qed.

Lemma er_lub_is_lub (S : Setof ENNReal) :
  @is_lub ENNReal_Poset S (er_lub S).
Proof.
  unfold er_lub.
  destruct (oracle (is_empty S)) as [Hempty | Hne].
  - rewrite is_empty_no_member in Hempty.
    split.
    + intros x Hx. now apply Hempty in Hx.
    + intros y _. apply er_zero_least.
  - destruct (oracle (er_has_inf S)) as [Hinf | Hnoinf].
    + split.
      * intros x Hx. destruct x; cbn; auto.
      * intros u Hu. specialize (Hu er_inf Hinf).
        destruct u; cbn in Hu; [contradiction|exact I].
    + destruct (oracle (er_finite_bounded S)) as [Hb | Hnb].
      * set (Hfv := er_finite_values_nonempty Hne Hnoinf).
        split.
        -- intros x Hx. destruct x as [[r Hr]|].
           ++ cbn. apply er_real_sup_upper. exists Hr. exact Hx.
           ++ exfalso. apply Hnoinf. exact Hx.
        -- intros u Hu. destruct u as [[b Hb0]|].
           ++ cbn. apply er_real_sup_least. intros r [Hr0 HrS].
              specialize (Hu (er_fin {| nn_val := r; nn_nonneg := Hr0 |}) HrS).
              exact Hu.
           ++ exact I.
      * split.
        -- intros x Hx. destruct x; cbn; auto.
        -- intros u Hu. destruct u as [[b Hb0]|].
           ++ exfalso. apply Hnb. exists b.
              intros r [Hr0 HrS].
              specialize (Hu (er_fin {| nn_val := r; nn_nonneg := Hr0 |}) HrS).
              exact Hu.
           ++ exact I.
Qed.

Program Definition ENNReal_DCPO : DCPO := {|
  dcpo_poset := ENNReal_Poset;
  lub := fun S _ => er_lub S
|}.
Next Obligation.
  intros S Hd. cbn. apply er_lub_is_lub.
Qed.

Program Definition ENNReal_CPO : CPO := {|
  dcpo_cpo := ENNReal_DCPO;
  bot := er_zero;
  bot_least := er_zero_least
|}.

Program Definition er_of_R (r : R) (Hr : 0 <= r) : ENNReal :=
  er_fin {| nn_val := r; nn_nonneg := Hr |}.

Program Definition nn_plus (a b : NNReal) : NNReal :=
  {| nn_val := nn_val a + nn_val b |}.
Next Obligation.
  intros [a Ha] [b Hb]. cbn. lra.
Qed.

Definition er_plus (x y : ENNReal) : ENNReal :=
  match x, y with
  | er_inf, _ => er_inf
  | _, er_inf => er_inf
  | er_fin a, er_fin b => er_fin (nn_plus a b)
  end.

Lemma er_plus_comm (x y : ENNReal) : er_plus x y = er_plus y x.
Proof.
  destruct x as [[x Hx]|], y as [[y Hy]|]; cbn; auto.
  f_equal. apply nnreal_equal. cbn. lra.
Qed.

Lemma er_plus_zero_l (x : ENNReal) : er_plus er_zero x = x.
Proof.
  destruct x as [[x Hx]|]; cbn; auto.
  f_equal. apply nnreal_equal. cbn. lra.
Qed.

Lemma er_plus_mono_right (a : ENNReal) :
  is_monotonic (P1 := ENNReal_Poset) (P2 := ENNReal_Poset) (er_plus a).
Proof.
  intros x y Hxy.
  destruct a as [[a Ha]|], x as [[x Hx]|], y as [[y Hy]|]; cbn in *; auto; try contradiction.
  lra.
Qed.

Lemma er_plus_mono_left (b : ENNReal) :
  is_monotonic (P1 := ENNReal_Poset) (P2 := ENNReal_Poset) (fun a => er_plus a b).
Proof.
  intros x y Hxy.
  rewrite (er_plus_comm x b), (er_plus_comm y b).
  now apply er_plus_mono_right.
Qed.

Lemma er_plus_commutes_lub_right (a : ENNReal) :
  forall (S : Setof ENNReal) (l : ENNReal), @is_directed ENNReal_Poset S ->
    @commutes_with_lub ENNReal_Poset ENNReal_Poset (er_plus a) S l.
Proof.
  intros S l Hd Hlub.
  destruct a as [[a Ha]|].
  - split.
    + intros z Hz.
      destruct Hz as [x [Hx ->]].
      apply er_plus_mono_right.
      apply (proj1 Hlub). exact Hx.
    + intros u Hu.
      destruct u as [[b Hb]|]; [| destruct l; exact I].
      destruct Hd as [HneS HdirS].
      apply (proj1 (not_empty_member S)) in HneS.
      destruct HneS as [x0 Hx0].
      assert (Hab : 0 <= b - a).
      {
        specialize (Hu (er_plus (er_fin {| nn_val := a; nn_nonneg := Ha |}) x0)).
        assert (Hm : member (fmap S (er_plus (er_fin {| nn_val := a; nn_nonneg := Ha |})))
                            (er_plus (er_fin {| nn_val := a; nn_nonneg := Ha |}) x0)).
        { exists x0. split; auto. }
        specialize (Hu Hm).
        destruct x0 as [[x Hx]|]; cbn in Hu; [lra|contradiction].
      }
      set (c := {| nn_val := b - a; nn_nonneg := Hab |} : NNReal).
      assert (HupperS : is_upper (P := ENNReal_Poset) S (er_fin c)).
      {
        intros x Hx.
        specialize (Hu (er_plus (er_fin {| nn_val := a; nn_nonneg := Ha |}) x)).
        assert (Hm : member (fmap S (er_plus (er_fin {| nn_val := a; nn_nonneg := Ha |})))
                            (er_plus (er_fin {| nn_val := a; nn_nonneg := Ha |}) x)).
        { exists x. split; auto. }
        specialize (Hu Hm).
        destruct x as [[r Hr]|]; cbn in Hu |- *; [lra|contradiction].
      }
      specialize ((proj2 Hlub) (er_fin c) HupperS) as Hlc.
      destruct l as [[d Hd0]|]; cbn in Hlc |- *; [lra|contradiction].
  - split.
    + intros z Hz. destruct z; cbn; auto.
    + intros u Hu.
      destruct Hd as [HneS _].
      apply (proj1 (not_empty_member S)) in HneS.
      destruct HneS as [x Hx].
      specialize (Hu er_inf).
      assert (Hm : member (fmap S (er_plus er_inf)) er_inf).
      { exists x. split.
        - exact Hx.
        - destruct x; reflexivity.
      }
      specialize (Hu Hm).
      destruct u; cbn in Hu |- *; [contradiction|exact I].
Qed.

Lemma er_plus_cont_right (a : ENNReal) :
  @is_continuous ENNReal_DCPO ENNReal_DCPO (er_plus a).
Proof.
  apply mono_commutes_implies_continuous.
  - apply er_plus_mono_right.
  - exact (er_plus_commutes_lub_right a).
Qed.

Lemma er_plus_cont_left (b : ENNReal) :
  @is_continuous ENNReal_DCPO ENNReal_DCPO (fun a => er_plus a b).
Proof.
  assert (Heq : (fun a : ENNReal => er_plus a b) = er_plus b).
  {
    apply functional_extensionality.
    intro a.
    apply er_plus_comm.
  }
  exact (eq_ind_r (fun f => @is_continuous ENNReal_DCPO ENNReal_DCPO f)
    (er_plus_cont_right b) Heq).
Qed.

Program Definition er_scale_fin (c : R) (Hc : 0 <= c) (a : NNReal) : NNReal :=
  {| nn_val := c * nn_val a |}.
Next Obligation.
  intros c Hc [a Ha]. cbn. nra.
Qed.

Definition er_scale (c : R) (Hc : 0 <= c) (x : ENNReal) : ENNReal :=
  match x with
  | er_fin a => er_fin (er_scale_fin Hc a)
  | er_inf => if Req_dec_T c 0 then er_zero else er_inf
  end.

Lemma er_scale_zero (x : ENNReal) : @er_scale 0 (Rle_refl 0) x = er_zero.
Proof.
  destruct x as [[x Hx]|]; cbn.
  - unfold er_zero. f_equal. apply nnreal_equal. cbn. lra.
  - destruct Req_dec_T; [reflexivity|contradiction].
Qed.

Lemma er_scale_mono (c : R) (Hc : 0 <= c) :
  is_monotonic (P1 := ENNReal_Poset) (P2 := ENNReal_Poset) (@er_scale c Hc).
Proof.
  intros x y Hxy.
  destruct (Req_dec_T c 0) as [Hcz|Hcz].
  - subst c. replace Hc with (Rle_refl 0) by apply proof_irrelevance.
    repeat rewrite er_scale_zero. apply er_le_refl.
  - assert (Hcp : 0 < c) by lra.
    destruct x as [[x Hx]|], y as [[y Hy]|]; cbn in Hxy |- *; auto; try contradiction.
    + nra.
    + destruct Req_dec_T; [contradiction|exact I].
    + destruct Req_dec_T; [contradiction|exact I].
Qed.

Lemma er_scale_commutes_lub (c : R) (Hc : 0 <= c) :
  forall (S : Setof ENNReal) (l : ENNReal), @is_directed ENNReal_Poset S ->
    @commutes_with_lub ENNReal_Poset ENNReal_Poset (@er_scale c Hc) S l.
Proof.
  intros S l Hd Hlub.
  destruct (Req_dec_T c 0) as [Hcz|Hcz].
  - subst c. replace Hc with (Rle_refl 0) by apply proof_irrelevance.
    split.
    + intros z [x [Hx ->]]. rewrite er_scale_zero. apply er_zero_least.
    + intros u Hu. rewrite er_scale_zero. apply er_zero_least.
  - assert (Hcp : 0 < c) by lra.
    split.
    + intros z [x [Hx ->]].
      apply er_scale_mono.
      apply (proj1 Hlub). exact Hx.
    + intros u Hu.
      destruct u as [[b Hb]|].
      * set (q := b / c : R).
        assert (Hq : 0 <= q).
        { unfold q, Rdiv. apply Rmult_le_pos; auto. left. now apply Rinv_0_lt_compat. }
        set (ub := er_fin {| nn_val := q; nn_nonneg := Hq |} : ENNReal).
        assert (HupperS : is_upper (P := ENNReal_Poset) S ub).
        {
          intros x Hx.
          specialize (Hu (@er_scale c Hc x)).
          assert (Hm : member (fmap S (@er_scale c Hc)) (@er_scale c Hc x)).
          { exists x. split; auto. }
          specialize (Hu Hm).
          destruct x as [[r Hr]|]; cbn in Hu |- *.
          - unfold q. apply (Rmult_le_reg_l c).
            + exact Hcp.
            + replace (c * (b / c)) with b by (field; lra).
              exact Hu.
          - destruct (Req_dec_T c 0) as [Heq|Hneq].
            + contradiction.
            + exact Hu.
        }
        specialize ((proj2 Hlub) ub HupperS) as Hlu.
        destruct l as [[d Hd0]|]; cbn in Hlu |- *.
        -- unfold q in Hlu.
           assert (Hmul : c * d <= c * (b / c)).
           { apply Rmult_le_compat_l; [lra|exact Hlu]. }
           replace (c * (b / c)) with b in Hmul by (field; lra).
           exact Hmul.
        -- contradiction.
      * destruct l as [[d Hd0]|]; cbn.
        -- exact I.
        -- destruct (Req_dec_T c 0) as [Heq|Hneq].
           ++ contradiction.
           ++ exact I.
Qed.

Lemma er_scale_cont (c : R) (Hc : 0 <= c) :
  @is_continuous ENNReal_DCPO ENNReal_DCPO (@er_scale c Hc).
Proof.
  apply mono_commutes_implies_continuous.
  - apply er_scale_mono.
  - exact (@er_scale_commutes_lub c Hc).
Qed.

Lemma er_one_minus_nonneg (p : R) : p <= 1 -> 0 <= 1 - p.
Proof. lra. Qed.

Definition er_mix (p : R) (Hp : 0 <= p <= 1) (x y : ENNReal) : ENNReal :=
  er_plus (@er_scale p (proj1 Hp) x)
          (@er_scale (1-p) (@er_one_minus_nonneg p (proj2 Hp)) y).

Lemma er_mix_cont_pair (p : R) (Hp : 0 <= p <= 1) :
  @is_continuous
    (PROD_DCPO ENNReal_DCPO ENNReal_DCPO)
    ENNReal_DCPO
    (fun xy => @er_mix p Hp (fst xy) (snd xy)).
Proof.
  unfold er_mix.
  apply argwise_continuous.
  - intro x. cbn.
    eapply (comp_is_continuous
      (P1:=ENNReal_DCPO) (P2:=ENNReal_DCPO) (P3:=ENNReal_DCPO)
      (er_plus (@er_scale p (proj1 Hp) x))
      (@er_scale (1-p) (@er_one_minus_nonneg p (proj2 Hp)))).
    + apply er_plus_cont_right.
    + apply er_scale_cont.
  - intro y. cbn.
    eapply (comp_is_continuous
      (P1:=ENNReal_DCPO) (P2:=ENNReal_DCPO) (P3:=ENNReal_DCPO)
      (fun a => er_plus a
        (@er_scale (1-p) (@er_one_minus_nonneg p (proj2 Hp)) y))
      (@er_scale p (proj1 Hp))).
    + apply er_plus_cont_left.
    + apply er_scale_cont.
Qed.

Definition er_one : ENNReal :=
  @er_of_R 1 Rle_0_1.

Lemma er_plus_fin (a b : NNReal) :
  er_plus (er_fin a) (er_fin b) = er_fin (nn_plus a b).
Proof. reflexivity. Qed.

Lemma er_scale_fin_eq (c : R) (Hc : 0 <= c) (a : NNReal) :
  @er_scale c Hc (er_fin a) = er_fin (er_scale_fin Hc a).
Proof. reflexivity. Qed.

Lemma er_mix_fin (p : R) (Hp : 0 <= p <= 1) (x y : NNReal) :
  @er_mix p Hp (er_fin x) (er_fin y) =
  er_fin (nn_plus (er_scale_fin (proj1 Hp) x)
    (er_scale_fin (@er_one_minus_nonneg p (proj2 Hp)) y)).
Proof. reflexivity. Qed.

Lemma er_fin_inj (a b : NNReal) : er_fin a = er_fin b -> a = b.
Proof. intro H; now inversion H. Qed.

Lemma er_of_R_eq (r s : R) (Hr : 0 <= r) (Hs : 0 <= s) :
  r = s -> @er_of_R r Hr = @er_of_R s Hs.
Proof.
  intro H; subst s. unfold er_of_R.
  apply f_equal. apply nnreal_equal. reflexivity.
Qed.

Lemma er_plus_of_R (r s : R) (Hr : 0 <= r) (Hs : 0 <= s) :
  er_plus (@er_of_R r Hr) (@er_of_R s Hs) =
  @er_of_R (r+s) (Rplus_le_le_0_compat _ _ Hr Hs).
Proof.
  unfold er_of_R, er_plus. f_equal. apply nnreal_equal. reflexivity.
Qed.

Lemma er_scale_of_R (c r : R) (Hc : 0 <= c) (Hr : 0 <= r) :
  @er_scale c Hc (@er_of_R r Hr) =
  @er_of_R (c*r) (Rmult_le_pos _ _ Hc Hr).
Proof.
  unfold er_of_R, er_scale. f_equal. apply nnreal_equal. reflexivity.
Qed.

Lemma er_mix_of_R (p : R) (Hp : 0 <= p <= 1)
  (x y : R) (Hx : 0 <= x) (Hy : 0 <= y) :
  @er_mix p Hp (@er_of_R x Hx) (@er_of_R y Hy) =
  @er_of_R (p*x + (1-p)*y)
    (Rplus_le_le_0_compat _ _
      (Rmult_le_pos _ _ (proj1 Hp) Hx)
      (Rmult_le_pos _ _ (@er_one_minus_nonneg p (proj2 Hp)) Hy)).
Proof.
  unfold er_mix.
  rewrite er_scale_of_R, er_scale_of_R, er_plus_of_R.
  apply er_of_R_eq. reflexivity.
Qed.

Lemma er_mix_mono (p : R) (Hp : 0 <= p <= 1)
  (x1 x2 y1 y2 : ENNReal) :
  er_le x1 x2 -> er_le y1 y2 ->
  er_le (@er_mix p Hp x1 y1) (@er_mix p Hp x2 y2).
Proof.
  intros Hx Hy.
  pose proof (continuous_implies_monotonic _ (@er_mix_cont_pair p Hp)) as Hm.
  unfold is_monotonic in Hm.
  exact (Hm (x1,y1) (x2,y2) (conj Hx Hy)).
Qed.
