From Domain Require Export Kleene.

(* Scott-inclusiveness/admissibility for predicates over CPOs. *)
Definition is_inclusive {D : CPO} (P : D -> Prop) : Prop :=
  forall (S : Setof D) (Hd : is_directed S),
    (forall x, S x -> P x) ->
    P (lub S Hd).

Lemma ffix_induction {D : CPO} (F : D -> D) (P : D -> Prop) :
  is_continuous F ->
  is_inclusive P ->
  P bot ->
  (forall x, P x -> P (F x)) ->
  P (ffix F).
Proof.
intros HF HP Hbot Hstep.
unfold ffix.
rewrite (lub_or_bot_eq _
  (iterate_directed F (continuous_implies_monotonic _ HF))).
apply HP.
intros x Hx.
  destruct Hx as (n & ->).
  induction n; cbn; auto.
Qed.

Lemma inclusive_true {D : CPO} :
  is_inclusive (fun _ : D => True).
Proof.
intros S HD Hall; exact I.
Qed.

Lemma inclusive_and {D : CPO} (P Q : D -> Prop) :
  is_inclusive P ->
  is_inclusive Q ->
  is_inclusive (fun x => P x /\ Q x).
Proof.
intros HP HQ S HD Hall.
split.
- apply HP; auto.
  intros x Hx; now destruct (Hall x Hx).
- apply HQ; auto.
  intros x Hx; now destruct (Hall x Hx).
Qed.

Lemma inclusive_forall {D : CPO} {I : Type} (P : I -> D -> Prop) :
  (forall i, is_inclusive (P i)) ->
  is_inclusive (fun x => forall i, P i x).
Proof.
intros HP S HD Hall i.
apply (HP i).
intros x Hx.
now apply Hall.
Qed.

Lemma inclusive_preimage {D E : CPO} (f : D -> E) (P : E -> Prop) :
  is_continuous f ->
  is_inclusive P ->
  is_inclusive (fun x => P (f x)).
Proof.
intros Hf HP S HD Hall.
destruct (Hf S HD) as [Hdir Heq].
rewrite Heq.
apply HP; auto.
intros y Hy.
destruct Hy as (x & Hx & ->).
now apply Hall.
Qed.

Lemma inclusive_below {D : CPO} (d : D) :
  is_inclusive (fun x : D => x <= d).
Proof.
intros S HD Hall.
destruct (lub_is_lub S HD) as [_ Hleast].
apply Hleast.
exact Hall.
Qed.

Lemma inclusive_eq_bot {D : CPO} :
  is_inclusive (fun x : D => x = bot).
Proof.
  intros S HD Hall.
  apply antisym.
  - apply (inclusive_below bot S HD).
    intros x Hx.
    rewrite (Hall x Hx).
    apply refl.
  - apply bot_least.
Qed.

Lemma inclusive_impl {D : CPO} (A : Prop) (P : D -> Prop) :
  is_inclusive P ->
  is_inclusive (fun x => A -> P x).
Proof.
  intros HP S HD Hall HA.
  apply HP.
  intros x Hx.
  exact (Hall x Hx HA).
Qed.

Lemma inclusive_continuous_eq_bot {D E : CPO} (f : D -> E) :
  is_continuous f ->
  is_inclusive (fun x => f x = bot).
Proof.
  intro Hf.
  apply (inclusive_preimage f (fun y : E => y = bot)).
  - exact Hf.
  - apply inclusive_eq_bot.
Qed.

Lemma inclusive_continuous_eq {D E : CPO} (f g : D -> E) :
  is_continuous f ->
  is_continuous g ->
  is_inclusive (fun x => f x = g x).
Proof.
  intros Hf Hg S HD Hall.
  destruct (Hf S HD) as [Hdf Hflub].
  destruct (Hg S HD) as [Hdg Hglub].
  etransitivity; [exact Hflub|].
  etransitivity; [|symmetry; exact Hglub].
  apply lub_eq.
  apply set_equal.
  intro y; split; intros Hy.
  - destruct Hy as [x [Hx ->]].
    exists x; split; [exact Hx|].
    exact (Hall x Hx).
  - destruct Hy as [x [Hx ->]].
    exists x; split; [exact Hx|].
    symmetry.
    exact (Hall x Hx).
Qed.
