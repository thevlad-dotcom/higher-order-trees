From Stdlib Require Import Classical.
From Domain Require Export DCPO.

(* disjoint sum of two posets *)
Definition sum_le{A B : Poset} (p q : A + B) : Prop :=
match p, q with
| inl a, inl a' => a <= a'
| inr b, inr b' => b <= b'
| _, _ => False
end.

Lemma sum_le_refl{A B : Poset} (p : A + B) : sum_le p p.
Proof.
destruct p; cbn; apply refl.
Qed.

Lemma sum_le_trans{A B : Poset} (p q r : A + B) :
sum_le p q -> sum_le q r -> sum_le p r.
Proof.
destruct p, q, r; cbn; try tauto; apply trans.
Qed.

Lemma sum_le_antisym{A B : Poset} (p q : A + B) :
sum_le p q -> sum_le q p -> p = q.
Proof.
destruct p, q; cbn; try tauto; intros H1 H2; f_equal; now apply antisym.
Qed.

Definition SUM_Poset (A B : Poset) : Poset :=
{|
  carrier := A + B;
  ord := sum_le;
  refl := sum_le_refl;
  trans := sum_le_trans;
  antisym := sum_le_antisym
|}.

(* components of a set of the sum *)
Definition unl{A B : Type} (S : Setof (A + B)) : Setof A :=
fun a => member S (inl a).

Definition unr{A B : Type} (S : Setof (A + B)) : Setof B :=
fun b => member S (inr b).

Section SumDCPO.

Variables A B : DCPO.

Lemma unl_directed (S : Setof (A + B)) :
is_directed (P := SUM_Poset A B) S ->
(exists a, member S (inl a)) ->
is_directed (unl S) /\ forall p, member S p -> exists a, p = inl a.
Proof.
intros (Hne & Hd) (a0 & Ha0).
split.
-
 split.
 +
  rewrite not_empty_member.
  now exists a0.
 +
  intros a1 a2 H1 H2.
  destruct (Hd _ _ H1 H2) as ([a | b] & Hz & Hle1 & Hle2);
   [ | contradiction].
  now exists a.
-
 intros p Hp.
 destruct (Hd _ _ Ha0 Hp) as ([a | b] & Hz & Hle1 & Hle2);
  [ | contradiction].
 destruct p as [a' | b']; [now exists a' | contradiction].
Qed.

Lemma unr_directed (S : Setof (A + B)) :
is_directed (P := SUM_Poset A B) S ->
~ (exists a, member S (inl a)) ->
is_directed (unr S) /\ forall p, member S p -> exists b, p = inr b.
Proof.
intros (Hne & Hd) Hnl.
assert (Hall : forall p, member S p -> exists b, p = inr b).
{
 intros [a | b] Hp; [ | now exists b].
 contradict Hnl.
 now exists a.
}
split; auto.
split.
-
 rewrite not_empty_member.
 rewrite not_empty_member in Hne.
 destruct Hne as (p & Hp).
 destruct (Hall p Hp) as (b & Heq); subst.
 now exists b.
-
 intros b1 b2 H1 H2.
 destruct (Hd _ _ H1 H2) as ([a | b] & Hz & Hle1 & Hle2);
  [contradiction | ].
 now exists b.
Qed.

Definition SUM_lub (S : Setof (A + B))
(Hd : is_directed (P := SUM_Poset A B) S) : A + B :=
match oracle (exists a, member S (inl a)) with
| left H => inl (lub (unl S) (proj1 (unl_directed S Hd H)))
| right H => inr (lub (unr S) (proj1 (unr_directed S Hd H)))
end.

Lemma SUM_lub_is_lub (S : Setof (A + B))
(Hd : is_directed (P := SUM_Poset A B) S) :
is_lub (P := SUM_Poset A B) S (SUM_lub S Hd).
Proof.
unfold SUM_lub.
destruct (oracle (exists a, member S (inl a))) as [H | H].
-
 set (pf := proj1 (unl_directed S Hd H)).
 clearbody pf.
 destruct (unl_directed S Hd H) as (Hdl & Hall).
 split.
 +
  intros p Hp.
  destruct (Hall p Hp) as (a & Heq); subst.
  cbn.
  now apply lub_is_upper.
 +
  intros z Hz.
  destruct H as (a0 & Ha0).
  destruct z as [z | z]; [ | exact (Hz _ Ha0)].
  cbn.
  apply lub_is_minimal.
  intros a Ha.
  exact (Hz _ Ha).
-
 set (pf := proj1 (unr_directed S Hd H)).
 clearbody pf.
 destruct (unr_directed S Hd H) as (Hdr & Hall).
 split.
 +
  intros p Hp.
  destruct (Hall p Hp) as (b & Heq); subst.
  cbn.
  now apply lub_is_upper.
 +
  intros z Hz.
  destruct Hdr as (Hne & _).
  rewrite not_empty_member in Hne.
  destruct Hne as (b0 & Hb0).
  destruct z as [z | z]; [exact (Hz _ Hb0) | ].
  cbn.
  apply lub_is_minimal.
  intros b Hb.
  exact (Hz _ Hb).
Qed.

Definition SUM_DCPO : DCPO :=
{|
  dcpo_poset := SUM_Poset A B;
  lub := SUM_lub;
  lub_is_lub := SUM_lub_is_lub
|}.

Lemma inl_is_monotonic :
is_monotonic (P1 := A) (P2 := SUM_Poset A B) inl.
Proof.
intros x y Hle; exact Hle.
Qed.

Lemma inr_is_monotonic :
is_monotonic (P1 := B) (P2 := SUM_Poset A B) inr.
Proof.
intros x y Hle; exact Hle.
Qed.

Lemma sum_lub_inl (S : Setof (A + B)) (l : A) :
is_directed (P := SUM_Poset A B) S ->
is_lub (P := SUM_Poset A B) S (inl l) ->
is_directed (unl S) /\ is_lub (unl S) l.
Proof.
intros Hd (Hup & Hmin).
assert (Hex : exists a, member S (inl a)).
{
 destruct Hd as (Hne & _).
 rewrite not_empty_member in Hne.
 destruct Hne as ([a | b] & Hp); [now exists a | ].
 contradiction (Hup _ Hp).
}
destruct (unl_directed S Hd Hex) as (Hdl & Hall).
split; auto.
split.
-
 intros a Ha.
 exact (Hup _ Ha).
-
 intros z Hz.
 apply (Hmin (inl z)).
 intros p Hp.
 destruct (Hall p Hp) as (a & Heq); subst.
 cbn.
 now apply Hz.
Qed.

Lemma sum_lub_inr (S : Setof (A + B)) (l : B) :
is_directed (P := SUM_Poset A B) S ->
is_lub (P := SUM_Poset A B) S (inr l) ->
is_directed (unr S) /\ is_lub (unr S) l.
Proof.
intros Hd (Hup & Hmin).
assert (Hnex : ~ exists a, member S (inl a)).
{
 intros (a & Ha).
 contradiction (Hup _ Ha).
}
destruct (unr_directed S Hd Hnex) as (Hdr & Hall).
split; auto.
split.
-
 intros b Hb.
 exact (Hup _ Hb).
-
 intros z Hz.
 apply (Hmin (inr z)).
 intros p Hp.
 destruct (Hall p Hp) as (b & Heq); subst.
 cbn.
 now apply Hz.
Qed.

End SumDCPO.


(* case analysis on a sum is continuous *)
Section SumCase.

Variables A B C : DCPO.
Variable f : A -> C.
Variable g : B -> C.

Definition sum_case (p : A + B) : C :=
match p with
| inl a => f a
| inr b => g b
end.

Lemma sum_case_is_continuous :
is_continuous (P1 := A) (P2 := C) f ->
is_continuous (P1 := B) (P2 := C) g ->
is_continuous (P1 := SUM_DCPO A B) (P2 := C) sum_case.
Proof.
intros Hf Hg.
apply continuous_iff_mono_commutes; split.
-
 intros [a | b] [a' | b'] Hle; cbn in *; try contradiction.
 +
  now apply (continuous_implies_monotonic _ Hf).
 +
  now apply (continuous_implies_monotonic _ Hg).
-
 intros S l Hd Hl.
 destruct l as [l | l].
 +
  destruct (@sum_lub_inl A B S l Hd Hl) as (Hdl & Hll).
  apply continuous_iff_mono_commutes in Hf.
  destruct Hf as (_ & Hf).
  destruct (Hf _ _ Hdl Hll) as (Hfu & Hfm).
  destruct Hl as (Hu & _).
  split.
  *
   intros y (p & Hp & Ey); subst.
   specialize (Hu _ Hp) as Hle.
   destruct p as [a | b]; [ | contradiction].
   apply Hfu.
   now exists a.
  *
   intros y Hy.
   apply Hfm.
   intros z (a & Ha & Ez); subst.
   apply Hy.
   now exists (inl a).
 +
  destruct (@sum_lub_inr A B S l Hd Hl) as (Hdl & Hll).
  apply continuous_iff_mono_commutes in Hg.
  destruct Hg as (_ & Hg).
  destruct (Hg _ _ Hdl Hll) as (Hgu & Hgm).
  destruct Hl as (Hu & _).
  split.
  *
   intros y (p & Hp & Ey); subst.
   specialize (Hu _ Hp) as Hle.
   destruct p as [a | b]; [contradiction | ].
   apply Hgu.
   now exists b.
  *
   intros y Hy.
   apply Hgm.
   intros z (b & Hb & Ez); subst.
   apply Hy.
   now exists (inr b).
Qed.

End SumCase.

(* injections are continuous *)
Lemma inl_is_continuous (A B : DCPO) :
is_continuous (P1 := A) (P2 := SUM_DCPO A B) inl.
Proof.
apply continuous_iff_mono_commutes; split.
-
 intros x y Hle; exact Hle.
-
 intros S l (Hne & Hd) (Hu & Hmin).
 split.
 +
  intros y (x & Hx & Ey); subst.
  exact (Hu x Hx).
 +
  intros y Hy.
  apply not_empty_member in Hne.
  destruct Hne as (x0 & Hx0).
  specialize (Hy (inl x0)) as H0.
  destruct y as [a | b].
  *
   apply Hmin.
   intros x Hx.
   apply (Hy (inl x)).
   now exists x.
  *
   exfalso.
   apply H0.
   now exists x0.
Qed.

Lemma inr_is_continuous (A B : DCPO) :
is_continuous (P1 := B) (P2 := SUM_DCPO A B) inr.
Proof.
apply continuous_iff_mono_commutes; split.
-
 intros x y Hle; exact Hle.
-
 intros S l (Hne & Hd) (Hu & Hmin).
 split.
 +
  intros y (x & Hx & Ey); subst.
  exact (Hu x Hx).
 +
  intros y Hy.
  apply not_empty_member in Hne.
  destruct Hne as (x0 & Hx0).
  specialize (Hy (inr x0)) as H0.
  destruct y as [a | b].
  *
   exfalso.
   apply H0.
   now exists x0.
  *
   apply Hmin.
   intros x Hx.
   apply (Hy (inr x)).
   now exists x.
Qed.
