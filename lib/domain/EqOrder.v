From Domain Require Export ContSum Discrete Cont.

Set Implicit Arguments.

(* orders that relate an element only to itself *)
Definition eq_order (D : Poset) : Prop :=
forall x y : D, x <= y -> x = y.

Lemma eq_order_discrete (A : Type) : eq_order (discrete_Poset A).
Proof.
intros x y H.
exact H.
Qed.

Lemma eq_order_prod (A B : Poset) :
eq_order A -> eq_order B -> eq_order (PROD_Poset A B).
Proof.
intros HA HB [a b] [a' b'] [H1 H2].
cbn in H1, H2.
f_equal; auto.
Qed.

Lemma eq_order_sum (A B : Poset) :
eq_order A -> eq_order B -> eq_order (SUM_Poset A B).
Proof.
intros HA HB [a | b] [a' | b'] H; cbn in H; try contradiction;
 f_equal; auto.
Qed.

(* every function from such an order is continuous *)
Lemma eq_order_cont (D E : DCPO) (f : D -> E) :
eq_order D -> is_continuous f.
Proof.
intro HD.
rewrite continuous_iff_mono_commutes.
split.
- intros x y Hle.
  rewrite (HD x y Hle).
  apply refl.
- intros K l Hd Hl.
  assert (Hall : forall a, member K a -> a = l).
  {
    intros a Ha.
    apply HD.
    now apply Hl.
  }
  split.
  + intros y (a & Ha & Hy); subst.
    rewrite (Hall a Ha).
    apply refl.
  + intros b Hb.
    destruct Hd as (Hne & _).
    rewrite not_empty_member in Hne.
    destruct Hne as (a & Ha).
    apply Hb.
    exists a.
    split; [exact Ha | ].
    now rewrite (Hall a Ha).
Qed.

Definition eq_cont (D E : DCPO) (H : eq_order D) (f : D -> E) :
CONT D E :=
@Build_CONT D E f (@eq_order_cont D E f H).

(* found by instance search *)
Existing Class eq_order.
Global Existing Instance eq_order_discrete.
Global Existing Instance eq_order_sum.
Global Existing Instance eq_order_prod.
