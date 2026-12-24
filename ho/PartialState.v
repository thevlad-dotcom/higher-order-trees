From Stdlib Require Import FunctionalExtensionality.
From Domain Require Export EqOrder Scott.
From Logic Require Export Truth LiberalTruth.
From HO Require Export StateWp.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* propositions ordered by reverse implication *)
Definition LT : CPO := liberal_truth_CPO.

(* states in a domain, continuous postconditions *)
Section PartialState.

Variable S : ADM.
Variable X : CPO.

Local Abbreviation St := (ob S X).
Local Abbreviation F := (state_sig S X).
Local Abbreviation DS := (DSt St).

(* weakest liberal precondition: the instance for LT *)
Definition lwp (D : DCPO) (m : itree F D) (Q : CONT (DS D) LT) (s : St) : Prop :=
swp LT S X D m Q s.

Definition lhoare (D : DCPO) (P : St -> Prop) (m : itree F D)
(Q : CONT (DS D) LT) : Prop :=
forall s, P s -> lwp D m Q s.

Lemma lwp_fbot (D : DCPO) (Q : CONT (DS D) LT) (s : St) :
lwp D (fbot F D) Q s.
Proof.
unfold lwp. rewrite swp_bot. exact I.
Qed.

Lemma lwp_pure (D : DCPO) (x : D) (Q : CONT (DS D) LT) (s : St) :
lwp D (pure F D x) Q s = fonc Q (x, s).
Proof.
exact (swp_pure LT S X D x Q s).
Qed.

Lemma lwp_monotone (D : DCPO) (m : itree F D) (Q Q' : CONT (DS D) LT)
(s : St) :
(forall p, fonc Q p -> fonc Q' p) -> lwp D m Q s -> lwp D m Q' s.
Proof.
intro HQ. exact (swp_monotone LT S X D m Q' Q s HQ).
Qed.

Lemma lwp_fbind (D E : DCPO) (m : itree F D) (k : CONT D (itree F E))
(Q : CONT (DS E) LT) (s : St) :
lwp E (fbind m k) Q s =
lwp D m (dbind_post LT St sname (sLf F) (sBf F) (sdop LT S X)
  D E k Q) s.
Proof.
exact (swp_fbind LT S X D E m k Q s).
Qed.

Lemma lwp_fget (Q : CONT (DS St) LT) (s : St) :
lwp St fget Q s = fonc Q (s, s).
Proof.
exact (swp_fget LT S X Q s).
Qed.

Lemma lwp_fput (s' : St) (Q : CONT (DS U) LT) (s : St) :
lwp U (fput s') Q s = fonc Q (tt, s').
Proof.
exact (swp_fput LT S X s' Q s).
Qed.

Lemma lhoare_pure (D : DCPO) (P : St -> Prop) (x : D) (Q : CONT (DS D) LT) :
(forall s, P s -> fonc Q (x, s)) -> lhoare D P (pure F D x) Q.
Proof.
intros H s HP. rewrite lwp_pure. now apply H.
Qed.

Lemma lhoare_fbind (D E : DCPO) (P : St -> Prop) (m : itree F D)
(k : CONT D (itree F E)) (R : CONT (DS D) LT) (Q : CONT (DS E) LT) :
lhoare D P m R ->
(forall x s, fonc R (x, s) -> lwp E (fonc k x) Q s) ->
lhoare E P (fbind m k) Q.
Proof.
intros Hm Hk s HP.
rewrite lwp_fbind.
apply (lwp_monotone D m R); [ | now apply Hm].
intros [x s'] HR.
exact (Hk x s' HR).
Qed.

Lemma lhoare_consequence (D : DCPO) (P P' : St -> Prop) (m : itree F D)
(Q Q' : CONT (DS D) LT) :
(forall s, P' s -> P s) -> lhoare D P m Q ->
(forall p, fonc Q p -> fonc Q' p) -> lhoare D P' m Q'.
Proof.
intros Hpre Htr Hpost s HP'.
apply (lwp_monotone D m Q); auto.
Qed.

(* the precondition is continuous in the tree *)
Lemma lwp_continuous (D : DCPO) (Q : CONT (DS D) LT) (s : St) :
is_continuous (P1 := itree F D) (P2 := LT) (fun m => lwp D m Q s).
Proof.
exact (swp_continuous LT S X D Q s).
Qed.

Lemma lhoare_inclusive (D : DCPO) (P : St -> Prop) (Q : CONT (DS D) LT) :
is_inclusive (D := (itree F D)) (fun m => lhoare D P m Q).
Proof.
intros T HT Hall s HP.
destruct (lwp_continuous D Q s T HT) as [Hd' Heq].
change (lwp D (lub (d := itree F D) T HT) Q s).
rewrite Heq.
intros R (m & Hm & HR); subst.
exact (Hall m Hm s HP).
Qed.

(* congruent trees satisfy the same triples *)
Theorem lhoare_cong (D : DCPO) (P : St -> Prop) (Q : CONT (DS D) LT)
(m1 m2 : itree F D) :
@mcong (itree_monad F) (state_eqn S X) D m1 m2 ->
(lhoare D P m1 Q <-> lhoare D P m2 Q).
Proof.
intro Heq. unfold lhoare, lwp.
split; intros Hh s HP.
- rewrite <- (swp_cong LT S X D m1 m2 Q s Heq). now apply Hh.
- rewrite (swp_cong LT S X D m1 m2 Q s Heq). now apply Hh.
Qed.

End PartialState.

(* a set of states, postconditions given as predicates *)
Section PartialStateSets.

Variable S : Type.

Local Abbreviation St := (discrete_DCPO S).
Local Abbreviation SC := (const_adm St).
Local Abbreviation F := (state_effect St).

Definition spost (D : DCPO) (H : eq_order D) (Q : D -> S -> Prop) :
CONT (DSt St D) LT :=
@eq_cont (DSt St D) LT (eq_order_prod H (@eq_order_discrete S))
 (fun p : D * S => Q (fst p) (snd p)).

Definition shoare (D : DCPO) (H : eq_order D) (P : S -> Prop) (m : itree F D)
(Q : D -> S -> Prop) : Prop :=
lhoare SC UP D P m (spost D H Q).

Lemma shoare_pure (D : DCPO) (H : eq_order D) (P : S -> Prop)
(Q : D -> S -> Prop) (x : D) :
(forall s, P s -> Q x s) -> shoare D H P (pure F D x) Q.
Proof.
intro HPQ. now apply lhoare_pure.
Qed.

Lemma shoare_fget (H : eq_order St) (P : S -> Prop) :
shoare St H P (@fget SC UP) (fun x s => x = s /\ P s).
Proof.
intros s HP. rewrite lwp_fget. now split.
Qed.

Lemma shoare_fput (H : eq_order U) (P : S -> Prop) (s' : S) :
shoare U H P (@fput SC UP s') (fun _ s => s = s').
Proof.
intros s HP. rewrite lwp_fput. reflexivity.
Qed.

Lemma shoare_sbind (Y : Type) (E : DCPO) (HY : eq_order (discrete_DCPO Y))
(HE : eq_order E) (P : S -> Prop) (m : itree F (discrete_DCPO Y))
(k : Y -> itree F E) (R : Y -> S -> Prop) (Q : E -> S -> Prop) :
shoare (discrete_DCPO Y) HY P m R ->
(forall x, shoare E HE (R x) (k x) Q) ->
shoare E HE P (sbind m k) Q.
Proof.
intros Hm Hk.
apply (lhoare_fbind SC UP (discrete_DCPO Y) E P m (of_set (itree F E) k)
  (spost _ HY R) (spost _ HE Q) Hm).
intros x s HR.
exact (Hk x s HR).
Qed.

Lemma shoare_consequence (D : DCPO) (H : eq_order D) (P P' : S -> Prop)
(m : itree F D) (Q Q' : D -> S -> Prop) :
(forall s, P' s -> P s) -> shoare D H P m Q ->
(forall x s, Q x s -> Q' x s) -> shoare D H P' m Q'.
Proof.
intros Hpre Htr Hpost.
apply (lhoare_consequence SC UP D P P' m (spost _ H Q) (spost _ H Q'));
 auto.
intros [x s] HQ.
now apply Hpost.
Qed.

Theorem shoare_cong (D : DCPO) (H : eq_order D) (P : S -> Prop)
(Q : D -> S -> Prop) (m1 m2 : itree F D) :
@mcong (itree_monad F) (state_eqn SC UP) D m1 m2 ->
(shoare D H P m1 Q <-> shoare D H P m2 Q).
Proof.
apply lhoare_cong.
Qed.

End PartialStateSets.

(* the proofs about the order are found by instance search *)
Arguments shoare {S D H}.
Arguments shoare_pure {S D H}.
Arguments shoare_fget {S H}.
Arguments shoare_fput {S H}.
Arguments shoare_sbind {S Y E HY HE}.
Arguments shoare_consequence {S D H}.
Arguments shoare_cong {S D H}.

Notation "'{{L' P '}}' m '{{' Q '}}'" :=
 (@shoare _ _ _ P m Q)
 (at level 0, P at level 99, m at level 99, Q at level 99).
