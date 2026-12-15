From Stdlib Require Import PropExtensionality.
From Domain Require Export CPO.

Lemma truth_refl : forall P : Prop, P -> P.
Proof. tauto. Qed.

Lemma truth_trans : forall P Q R : Prop, (P -> Q) -> (Q -> R) -> P -> R.
Proof. tauto. Qed.

Lemma truth_antisym : forall P Q : Prop, (P -> Q) -> (Q -> P) -> P = Q.
Proof.
  intros P Q HPQ HQP.
  apply propositional_extensionality.
  tauto.
Qed.

Definition truth_Poset : Poset := {|
  carrier := Prop;
  ord := fun P Q => P -> Q;
  refl := truth_refl;
  trans := truth_trans;
  antisym := truth_antisym
|}.

Definition truth_lub (S : Setof truth_Poset) : truth_Poset :=
  exists P, member S P /\ P.

Lemma truth_lub_is_lub : forall S : Setof truth_Poset,
  is_directed S -> is_lub S (truth_lub S).
Proof.
  intros S _.
  split.
  - intros P HP HPtrue.
    exists P; auto.
  - intros Q HQ [P [HP HPtrue]].
    now apply (HQ P HP).
Qed.

Definition truth_DCPO : DCPO := {|
  dcpo_poset := truth_Poset;
  lub := fun S _ => truth_lub S;
  lub_is_lub := truth_lub_is_lub
|}.

Lemma truth_bot_least : forall P : truth_DCPO, False -> P.
Proof. tauto. Qed.

Definition truth_CPO : CPO := {|
  dcpo_cpo := truth_DCPO;
  bot := False;
  bot_least := truth_bot_least
|}.
