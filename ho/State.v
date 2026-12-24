From Logic Require Export Truth LiberalTruth.
From HO Require Export StateWp.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* propositions ordered by implication *)
Definition TT : CPO := truth_CPO.

(* states in a domain, continuous postconditions *)
Section StateGeneral.

Variable S : ADM.
Variable X : CPO.

Local Abbreviation St := (ob S X).
Local Abbreviation F := (state_sig S X).
Local Abbreviation DS := (DSt St).

Definition towp (D : DCPO) (m : itree F D) (Q : CONT (DS D) TT) (s : St) : Prop :=
swp TT S X D m Q s.

Definition tohoare (D : DCPO) (P : St -> Prop) (m : itree F D)
(Q : CONT (DS D) TT) : Prop :=
forall s, P s -> towp D m Q s.

Lemma towp_fbot (D : DCPO) (Q : CONT (DS D) TT) (s : St) :
~ towp D (fbot F D) Q s.
Proof.
unfold towp. rewrite swp_bot. intro H. exact H.
Qed.

Lemma towp_pure (D : DCPO) (x : D) (Q : CONT (DS D) TT) (s : St) :
towp D (pure F D x) Q s = fonc Q (x, s).
Proof.
exact (swp_pure TT S X D x Q s).
Qed.

Lemma towp_monotone (D : DCPO) (m : itree F D) (Q Q' : CONT (DS D) TT)
(s : St) :
(forall p, fonc Q p -> fonc Q' p) -> towp D m Q s -> towp D m Q' s.
Proof.
intro HQ. exact (swp_monotone TT S X D m Q Q' s HQ).
Qed.

Lemma towp_fbind (D E : DCPO) (m : itree F D) (k : CONT D (itree F E))
(Q : CONT (DS E) TT) (s : St) :
towp E (fbind m k) Q s =
towp D m (dbind_post TT St sname (sLf F) (sBf F) (sdop TT S X)
  D E k Q) s.
Proof.
exact (swp_fbind TT S X D E m k Q s).
Qed.

Lemma towp_fget (Q : CONT (DS St) TT) (s : St) :
towp St fget Q s = fonc Q (s, s).
Proof.
exact (swp_fget TT S X Q s).
Qed.

Lemma towp_fput (s' : St) (Q : CONT (DS U) TT) (s : St) :
towp U (fput s') Q s = fonc Q (tt, s').
Proof.
exact (swp_fput TT S X s' Q s).
Qed.

Lemma tohoare_pure (D : DCPO) (P : St -> Prop) (x : D) (Q : CONT (DS D) TT) :
(forall s, P s -> fonc Q (x, s)) -> tohoare D P (pure F D x) Q.
Proof.
intros H s HP. rewrite towp_pure. now apply H.
Qed.

Lemma tohoare_fbind (D E : DCPO) (P : St -> Prop) (m : itree F D)
(k : CONT D (itree F E)) (R : CONT (DS D) TT) (Q : CONT (DS E) TT) :
tohoare D P m R ->
(forall x s, fonc R (x, s) -> towp E (fonc k x) Q s) ->
tohoare E P (fbind m k) Q.
Proof.
intros Hm Hk s HP.
rewrite towp_fbind.
apply (towp_monotone D m R); [ | now apply Hm].
intros [x s'] HR.
exact (Hk x s' HR).
Qed.

Lemma tohoare_consequence (D : DCPO) (P P' : St -> Prop) (m : itree F D)
(Q Q' : CONT (DS D) TT) :
(forall s, P' s -> P s) -> tohoare D P m Q ->
(forall p, fonc Q p -> fonc Q' p) -> tohoare D P' m Q'.
Proof.
intros Hpre Htr Hpost s HP'.
apply (towp_monotone D m Q); auto.
Qed.

(* congruent trees satisfy the same triples *)
Theorem tohoare_cong (D : DCPO) (P : St -> Prop) (Q : CONT (DS D) TT)
(m1 m2 : itree F D) :
@mcong (itree_monad F) (state_eqn S X) D m1 m2 ->
(tohoare D P m1 Q <-> tohoare D P m2 Q).
Proof.
intro Heq. unfold tohoare, towp.
split; intros Hh s HP.
- rewrite <- (swp_cong TT S X D m1 m2 Q s Heq). now apply Hh.
- rewrite (swp_cong TT S X D m1 m2 Q s Heq). now apply Hh.
Qed.

End StateGeneral.

(* a set of states, postconditions given as predicates *)
Section State.

Variable S : Type.

Local Abbreviation St := (discrete_DCPO S).
Local Abbreviation SC := (const_adm St).
Local Abbreviation F := (state_effect St).

(* a predicate, as a postcondition *)
Definition tpost (D : DCPO) {H : eq_order D} (Q : D * S -> Prop) :
CONT (DSt St D) TT :=
@eq_cont (DSt St D) TT (eq_order_prod H (@eq_order_discrete S)) Q.

(* weakest precondition for total correctness *)
Definition twp (D : DCPO) {H : eq_order D} (m : itree F D) (Q : D * S -> Prop)
(s : S) : Prop :=
towp SC UP D m (tpost D Q) s.

Definition thoare (D : DCPO) {H : eq_order D} (P : S -> Prop) (m : itree F D)
(Q : D -> S -> Prop) : Prop :=
forall s, P s -> twp D m (fun xs => Q (fst xs) (snd xs)) s.

Lemma twp_fbot (D : DCPO) {H : eq_order D} (Q : D * S -> Prop) (s : S) :
~ twp D (fbot F D) Q s.
Proof.
exact (towp_fbot SC UP D (tpost D Q) s).
Qed.

Lemma twp_monotone (D : DCPO) {H : eq_order D} (m : itree F D)
(Q Q' : D * S -> Prop) (s : S) :
(forall xs, Q xs -> Q' xs) -> twp D m Q s -> twp D m Q' s.
Proof.
intro HQ. exact (towp_monotone SC UP D m (tpost D Q) (tpost D Q') s HQ).
Qed.

Lemma thoare_sret (Y : Type) {H : eq_order (discrete_DCPO Y)}
(P : S -> Prop) (Q : Y -> S -> Prop) (x : Y) :
(forall s, P s -> Q x s) -> thoare (discrete_DCPO Y) P (sret F x) Q.
Proof.
intros HPQ s HP. unfold twp, sret.
rewrite towp_pure. now apply HPQ.
Qed.

Lemma thoare_fget {H : eq_order St} (P : S -> Prop) :
thoare St P (@fget SC UP) (fun x s => x = s /\ P s).
Proof.
intros s HP. unfold twp.
rewrite towp_fget. now split.
Qed.

Lemma thoare_fput {H : eq_order U} (P : S -> Prop) (s' : S) :
thoare U P (@fput SC UP s') (fun _ s => s = s').
Proof.
intros s HP. unfold twp.
rewrite towp_fput. reflexivity.
Qed.

Lemma thoare_sbind (Y : Type) (E : DCPO) {HE : eq_order E} (P : S -> Prop)
(m : itree F (discrete_DCPO Y)) (k : Y -> itree F E)
(R : Y -> S -> Prop) (Q : E -> S -> Prop) :
@thoare (discrete_DCPO Y) (@eq_order_discrete Y) P m R ->
(forall x, thoare E (R x) (k x) Q) ->
thoare E P (sbind m k) Q.
Proof.
intros Hm Hk s HP. unfold twp, sbind.
rewrite towp_fbind.
apply (towp_monotone SC UP (discrete_DCPO Y) m
  (@tpost (discrete_DCPO Y) (@eq_order_discrete Y)
     (fun xs => R (fst xs) (snd xs)))); [ | now apply Hm].
intros [x s'] HR.
exact (Hk x s' HR).
Qed.

Lemma thoare_consequence (D : DCPO) {H : eq_order D} (P P' : S -> Prop)
(m : itree F D) (Q Q' : D -> S -> Prop) :
(forall s, P' s -> P s) -> thoare D P m Q ->
(forall x s, Q x s -> Q' x s) -> thoare D P' m Q'.
Proof.
intros Hpre Htr Hpost s HP'.
apply (twp_monotone D m (fun xs => Q (fst xs) (snd xs))).
- intros [x s'] HQ. now apply Hpost.
- now apply Htr, Hpre.
Qed.

(* congruent trees satisfy the same triples *)
Theorem thoare_cong (D : DCPO) {H : eq_order D} (P : S -> Prop)
(Q : D -> S -> Prop) (m1 m2 : itree F D) :
@mcong (itree_monad F) (state_eqn SC UP) D m1 m2 ->
(thoare D P m1 Q <-> thoare D P m2 Q).
Proof.
intro Heq. unfold thoare, twp.
split; intros Hh s HP.
- rewrite <- (swp_cong TT SC UP D m1 m2 _ s Heq). now apply Hh.
- rewrite (swp_cong TT SC UP D m1 m2 _ s Heq). now apply Hh.
Qed.

End State.

Arguments twp {S D H}.
Arguments thoare {S D H}.

Notation "'{{D' P '}}' m '{{' Q '}}'" :=
 (thoare P m Q)
 (at level 0, P at level 99, m at level 99, Q at level 99).
