From Stdlib Require Import FunctionalExtensionality.
From Prob Require Export Continuation.
From StateT Require Export StateT.
From Monad Require Export Iter.

Set Implicit Arguments.

Section ContinuationLogic.

Variable V : CPO.

Definition N : MONAD := cont_monad V.

(* weakest precondition of a continuous postcondition *)
Definition wp (D : DCPO) (m : N D) (Q : CONT D V) : V :=
fonc (m : CONT (QD V D) V) Q.

Definition quantitative_triple (D : DCPO) (P : V) (m : N D)
(Q : CONT D V) : Prop :=
P <= @wp D m Q.

Lemma wp_ret (D : DCPO) (x : D) (Q : CONT D V) :
@wp D (ret N D x) Q = fonc Q x.
Proof.
reflexivity.
Qed.

(* the postcondition x => wp (k x) Q *)
Definition wp_post (D E : DCPO) (k : CONT D (N E)) (Q : CONT E V) :
CONT D V :=
@inner V D E k Q.

Lemma wp_post_apply (D E : DCPO) (k : CONT D (N E)) (Q : CONT E V)
(x : D) :
fonc (@wp_post D E k Q) x = @wp E (fonc k x) Q.
Proof.
reflexivity.
Qed.

Lemma wp_bind (D E : DCPO) (m : N D) (k : CONT D (N E))
(Q : CONT E V) :
@wp E (@bind N D E m k) Q = @wp D m (@wp_post D E k Q).
Proof.
reflexivity.
Qed.

Lemma wp_monotone (D : DCPO) (m : N D) (Q Q' : CONT D V) :
(forall x, fonc Q x <= fonc Q' x) -> @wp D m Q <= @wp D m Q'.
Proof.
intro HQ.
unfold wp.
apply (continuous_implies_monotonic (P1 := QD V D) _
 (cont (m : CONT (QD V D) V))).
exact HQ.
Qed.

Lemma quantitative_consequence (D : DCPO) (P P' : V) (m : N D)
(Q Q' : CONT D V) :
P' <= P -> @quantitative_triple D P m Q ->
(forall x, fonc Q x <= fonc Q' x) ->
@quantitative_triple D P' m Q'.
Proof.
intros Hpre Htr Hpost.
unfold quantitative_triple in *.
eapply trans; [exact Hpre | ].
eapply trans; [exact Htr | ].
now apply wp_monotone.
Qed.

(* postcondition of one iteration of the loop *)
Definition iter_post (E : DCPO) (v : V) (Q : CONT E V) :
CONT (US E) V :=
@Build_CONT (US E) V (sum_case U E V (fun _ : unit => v) (fonc Q))
 (@sum_case_is_continuous U E V (fun _ : unit => v) (fonc Q)
  (@from_discrete_cont unit V (fun _ : unit => v)) (cont Q)).

Lemma wp_iter_unfold (E : DCPO) (m : N (US E)) (Q : CONT E V) :
@wp E (iter N E m) Q =
@wp (US E) m (@iter_post E (@wp E (iter N E m) Q) Q).
Proof.
transitivity
 (@wp E (@bind N (US E) E m (step_case N E (iter N E m))) Q);
 [now rewrite <- iter_fixpoint | ].
rewrite wp_bind.
f_equal.
apply CONT_equal.
extensionality r.
now destruct r.
Qed.

Lemma wp_while_unfold (cond : N B2) (body : N U) (Q : CONT U V) :
@wp U (while N cond body) Q =
@wp B2 cond (of_set V (fun b : bool =>
 if b
 then @wp U body
   (of_set V (fun _ : unit => @wp U (while N cond body) Q))
 else fonc Q tt)).
Proof.
transitivity
 (@wp U (mif N U cond (mseq N U body (while N cond body))
   (ret N U tt)) Q);
 [now rewrite <- while_fixpoint | ].
unfold mif.
rewrite wp_bind.
f_equal.
apply CONT_equal.
extensionality b.
destruct b; [ | reflexivity].
cbn.
unfold mseq.
change (@wp U (@bind N U U body
  (of_set (N U) (fun _ : unit => while N cond body))) Q =
 @wp U body
  (of_set V (fun _ : unit => @wp U (while N cond body) Q))).
rewrite wp_bind.
f_equal.
now apply CONT_equal.
Qed.

End ContinuationLogic.

Section StateLogic.

Variable V : CPO.
Variable S : Type.

(* state transformer over the continuation monad *)
Definition SN : MONAD := stateT_monad S (N V).

Definition state_wp (D : DCPO) (m : SN D) (Q : CONT (DS S D) V)
(s : S) : V :=
@wp V (DS S D) ((m : S -> N V (DS S D)) s) Q.

Definition state_quantitative_triple (D : DCPO) (P : S -> V)
(m : SN D) (Q : CONT (DS S D) V) : Prop :=
forall s, P s <= @state_wp D m Q s.

Lemma state_wp_ret (D : DCPO) (x : D) (Q : CONT (DS S D) V) (s : S) :
@state_wp D (ret SN D x) Q s = fonc Q (x, s).
Proof.
reflexivity.
Qed.

(* the postcondition (x, s) => state_wp (k x) Q s *)
Definition state_post (D E : DCPO) (k : CONT D (SN E))
(Q : CONT (DS S E) V) : CONT (DS S D) V :=
@wp_post V (DS S D) (DS S E) (@unc S (N V) D E k) Q.

Lemma state_post_apply (D E : DCPO) (k : CONT D (SN E))
(Q : CONT (DS S E) V) (x : D) (s : S) :
fonc (@state_post D E k Q) (x, s) = @state_wp E (fonc k x) Q s.
Proof.
reflexivity.
Qed.

Lemma state_wp_bind (D E : DCPO) (m : SN D) (k : CONT D (SN E))
(Q : CONT (DS S E) V) (s : S) :
@state_wp E (@bind SN D E m k) Q s =
@state_wp D m (@state_post D E k Q) s.
Proof.
reflexivity.
Qed.

Lemma state_wp_iter_unfold (E : DCPO) (m : SN (US E))
(Q : CONT (DS S E) V) (s : S) :
@state_wp E (iter SN E m) Q s =
@state_wp (US E) m
 (@state_post (US E) E (step_case SN E (iter SN E m)) Q) s.
Proof.
transitivity (@state_wp E
 (@bind SN (US E) E m (step_case SN E (iter SN E m))) Q s);
 [now rewrite <- iter_fixpoint | ].
apply state_wp_bind.
Qed.

(* the postcondition of one iteration, on its two cases *)
Lemma iter_post_inl (E : DCPO) (rec : SN E) (Q : CONT (DS S E) V)
(u : unit) (s : S) :
fonc (@state_post (US E) E (step_case SN E rec) Q) (inl u, s) =
@state_wp E rec Q s.
Proof.
reflexivity.
Qed.

Lemma iter_post_inr (E : DCPO) (rec : SN E) (Q : CONT (DS S E) V)
(y : E) (s : S) :
fonc (@state_post (US E) E (step_case SN E rec) Q) (inr y, s) =
fonc Q (y, s).
Proof.
reflexivity.
Qed.

(* continuation of the test of a loop *)
Definition while_cont (body : SN U) (rec : SN U) : CONT B2 (SN U) :=
of_set (SN U) (fun b : bool =>
 if b then mseq SN U body rec else ret SN U tt).

Lemma state_wp_while_unfold (cond : SN B2) (body : SN U)
(Q : CONT (DS S U) V) (s : S) :
@state_wp U (while SN cond body) Q s =
@state_wp B2 cond
 (@state_post B2 U (while_cont body (while SN cond body)) Q) s.
Proof.
transitivity (@state_wp U
 (mif SN U cond (mseq SN U body (while SN cond body))
  (ret SN U tt)) Q s);
 [now rewrite <- while_fixpoint | ].
apply state_wp_bind.
Qed.

Lemma while_post_true (body rec : SN U) (Q : CONT (DS S U) V) (s : S) :
fonc (@state_post B2 U (while_cont body rec) Q) (true, s) =
@state_wp U body
 (@state_post U U (of_set (SN U) (fun _ : unit => rec)) Q) s.
Proof.
reflexivity.
Qed.

Lemma while_post_false (body rec : SN U) (Q : CONT (DS S U) V) (s : S) :
fonc (@state_post B2 U (while_cont body rec) Q) (false, s) =
fonc Q (tt, s).
Proof.
reflexivity.
Qed.

End StateLogic.

(* arguments as before the move to DCPOs *)
Arguments iter_post V E v Q : assert.
Arguments state_post [V] [S] D [E] k Q.
Arguments state_post_apply [V] [S] D [E] k Q x s.
Arguments wp_post [V] D [E] k Q.
Arguments wp_post_apply [V] D [E] k Q x.
Arguments wp_ret V D x Q : assert.
