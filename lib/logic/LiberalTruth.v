From Stdlib Require Import PropExtensionality.
From Domain Require Export CPO Scott.

Lemma liberal_truth_refl : forall P : Prop, P -> P.
Proof. tauto. Qed.

Lemma liberal_truth_trans : forall P Q R : Prop,
  (Q -> P) -> (R -> Q) -> R -> P.
Proof. tauto. Qed.

Lemma liberal_truth_antisym : forall P Q : Prop,
  (Q -> P) -> (P -> Q) -> P = Q.
Proof.
  intros P Q HQP HPQ.
  apply propositional_extensionality.
  tauto.
Qed.

Definition liberal_truth_Poset : Poset := {|
  carrier := Prop;
  ord := fun P Q => Q -> P;
  refl := liberal_truth_refl;
  trans := liberal_truth_trans;
  antisym := liberal_truth_antisym
|}.

Definition liberal_truth_lub (S : Setof liberal_truth_Poset) :
  liberal_truth_Poset :=
  forall P, member S P -> P.

Lemma liberal_truth_lub_is_lub : forall S : Setof liberal_truth_Poset,
  is_directed S -> is_lub S (liberal_truth_lub S).
Proof.
  intros S _.
  split.
  - intros P HP HL.
    exact (HL P HP).
  - intros Q HQ HQtrue P HP.
    exact (HQ P HP HQtrue).
Qed.

Definition liberal_truth_DCPO : DCPO := {|
  dcpo_poset := liberal_truth_Poset;
  lub := fun S _ => liberal_truth_lub S;
  lub_is_lub := liberal_truth_lub_is_lub
|}.

Lemma liberal_truth_bot_least : forall P : liberal_truth_DCPO, P -> True.
Proof. tauto. Qed.

Definition liberal_truth_CPO : CPO := {|
  dcpo_cpo := liberal_truth_DCPO;
  bot := True;
  bot_least := liberal_truth_bot_least
|}.

Lemma liberal_truth_holds_inclusive :
  @is_inclusive liberal_truth_CPO (fun P : Prop => P).
Proof.
  intros S HD Hall.
  cbn.
  intros P HP.
  exact (Hall P HP).
Qed.
