From Stdlib Require Import Classical.
From Stdlib Require Export PropExtensionality.
From Domain Require Export FunSpace Lift ContSum Kleene Product ProdCont EqOrder.

(* same members, same lub *)
Lemma is_lub_ext{P : Poset} (X Y : Setof P) (l : P) :
(forall y, member X y <-> member Y y) -> is_lub X l -> is_lub Y l.
Proof.
intros H (Hu & Hm). split.
- intros y Hy. apply Hu. now apply H.
- intros u Hup. apply Hm. intros y Hy. apply Hup. now apply H.
Qed.

Section LiftFacts.

Variable D : DCPO.

Lemma lift_le_lift (u v : D) :
ord (p := LIFT_Poset D) (lift u) (lift v) <-> u <= v.
Proof.
split.
- intros [H | (u' & v' & H1 & H2 & H3)]; [discriminate|].
  injection H1; injection H2; intros; now subst.
- intro H. right. now exists u, v.
Qed.

Lemma lift_not_le_lbot (u : D) : ~ ord (p := LIFT_Poset D) (lift u) lbot.
Proof.
intros [H | (u' & v' & H1 & H2 & H3)]; discriminate.
Qed.

(* a directed set whose lub is defined has a defined element *)
Lemma lub_lift_ex (S : Setof (LIFT_Poset D)) (l : D) :
is_lub S (lift l) -> exists u, member S (lift u).
Proof.
intros (Hu & Hm).
apply NNPP. intro Hn.
apply (lift_not_le_lbot l).
apply Hm. intros y Hy.
destruct y as [u|]; [|apply refl].
exfalso. apply Hn. now exists u.
Qed.

End LiftFacts.

(* a continuous function as a function *)
Definition cont_fun{A B : DCPO} (c : CONT A B) : A -> B := fonc c.

(* a continuous function from a function and its continuity *)
Definition mkC {X Y : DCPO} (f : X -> Y)
(H : is_continuous (P1 := X) (P2 := Y) f) : CONT X Y := @Build_CONT X Y f H.

(* composition of continuous functions *)
Definition ccomp {A B C : DCPO} (f : CONT B C) (k : CONT A B) : CONT A C :=
@Build_CONT A C (fun x => fonc f (fonc k x))
  (comp_is_continuous (fonc f) (fonc k) (cont f) (cont k)).

Lemma eval_at_continuous (A B : DCPO) (a : A) :
is_continuous (P1 := CONT_DCPO A B) (P2 := B) (fun k : CONT A B => fonc k a).
Proof.
exact (comp_is_continuous (P1 := CONT_DCPO A B) (P2 := EXP_DCPO A B)
  (P3 := B) (fun h : EXP A B => h a) fonc
  (apply_exp_cont a) fonc_is_continuous).
Qed.

Lemma ccomp_continuous_fst (X Y Z : DCPO) (c : CONT X Y) :
is_continuous (P1 := CONT_DCPO Y Z) (P2 := CONT_DCPO X Z)
  (fun k => ccomp k c).
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO Y Z) (B := X) (C := Z)).
apply (exp_is_continuous (P := CONT_DCPO Y Z) (A := X) (B := Z)).
intro x. exact (eval_at_continuous Y Z (fonc c x)).
Qed.

Lemma ccomp_continuous_arg (X Y Z : DCPO) (k : CONT Y Z) :
is_continuous (P1 := CONT_DCPO X Y) (P2 := CONT_DCPO X Z)
  (fun c => ccomp k c).
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO X Y) (B := X) (C := Z)).
apply (exp_is_continuous (P := CONT_DCPO X Y) (A := X) (B := Z)).
intro x.
exact (comp_is_continuous (P1 := CONT_DCPO X Y) (P2 := Y) (P3 := Z)
  (fonc k) (fun c : CONT X Y => fonc c x) (cont k)
  (eval_at_continuous X Y x)).
Qed.

(* the strict extension of a continuous function is continuous *)
Section Strict.

Variable A : DCPO.
Variable C : CPO.
Variable f : A -> C.
Hypothesis f_cont : is_continuous (P1 := A) (P2 := C) f.

Definition sext (o : LIFT A) : C :=
match o with lift a => f a | lbot => bot end.

Lemma sext_mono : is_monotonic (P1 := LIFT_Poset A) (P2 := C) sext.
Proof.
intros o o' H. destruct o as [a|]; [|apply bot_least].
destruct o' as [a'|].
- apply (continuous_implies_monotonic _ f_cont).
  now apply (lift_le_lift A).
- now apply (lift_not_le_lbot A) in H.
Qed.

Lemma sext_continuous :
is_continuous (P1 := LIFT_DCPO A) (P2 := C) sext.
Proof.
apply mono_commutes_implies_continuous; [exact sext_mono|].
intros S s Hd Hl. split.
- intros y (o & Ho & Hy). subst. apply sext_mono. now apply (proj1 Hl).
- intros w Hw. destruct s as [a|]; [|apply bot_least].
  assert (Hns : S <> single lbot).
  { intro Heq. destruct (lub_lift_ex A S a Hl) as (u & Hu).
    rewrite Heq in Hu. discriminate Hu. }
  assert (Hu := lub_lift_unlift S Hd Hns).
  assert (Heq := is_lub_unique (P := LIFT_Poset A) S _ _ Hl Hu).
  injection Heq as Heq. cbn [sext]. rewrite Heq.
  destruct (f_cont _ (unlift_directed S Hd Hns)) as (Hdf & Hc).
  rewrite Hc.
  apply lub_is_minimal. intros y (b & Hb & Hy). subst.
  apply Hw. now exists (lift b).
Qed.

End Strict.

(* the one-point and two-point discrete domains *)
Definition U : DCPO := discrete_DCPO unit.
Definition B2 : DCPO := discrete_DCPO bool.
