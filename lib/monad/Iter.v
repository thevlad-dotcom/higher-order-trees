From Stdlib Require Export FunctionalExtensionality PropExtensionality.
From Domain Require Export ContSum Kleene.
From Monad Require Export Monad.

Set Implicit Arguments.

Definition U : DCPO := discrete_DCPO unit.
Definition B2 : DCPO := discrete_DCPO bool.

(* continue (left) or return a value of E (right) *)
Definition US (E : DCPO) : DCPO := SUM_DCPO U E.

Section Iter.

Variable M : MONAD.

Definition step_case (E : DCPO) (rec : M E) : CONT (US E) (M E) :=
@Build_CONT (US E) (M E)
 (@sum_case U E (M E) (fun _ : unit => rec) (ret M E))
 (@sum_case_is_continuous U E (M E) (fun _ : unit => rec) (ret M E)
  (@from_discrete_cont unit (M E) (fun _ : unit => rec))
  (ret_continuous M E)).

Lemma step_case_continuous (E : DCPO) :
is_continuous (P1 := M E) (P2 := CONT_DCPO (US E) (M E))
 (@step_case E).
Proof.
apply (@fonc_enough_for_cont (M E) (US E) (M E)).
apply (@exp_is_continuous (M E) (unit + E) (M E)).
intros [u | y].
-
 exact (@id_is_continuous (M E)).
-
 exact (@cst_is_continuous (M E) (M E) (ret M E y)).
Qed.

Definition iterF (E : DCPO) (m : M (US E)) (rec : M E) : M E :=
@bind M (US E) E m (@step_case E rec).

Lemma iterF_is_continuous (E : DCPO) (m : M (US E)) :
is_continuous (P1 := M E) (P2 := M E) (@iterF E m).
Proof.
exact (@comp_is_continuous (M E) (CONT_DCPO (US E) (M E)) (M E)
 (fun K => @bind M (US E) E m K) (@step_case E)
 (@bind_continuous_snd M (US E) E m) (@step_case_continuous E)).
Qed.

Lemma iterF_is_monotonic (E : DCPO) (m : M (US E)) :
is_monotonic (P1 := M E) (P2 := M E) (@iterF E m).
Proof.
exact (continuous_implies_monotonic _ (@iterF_is_continuous E m)).
Qed.

Definition iter (E : DCPO) (m : M (US E)) : M E :=
ffix (X := (M E)) (@iterF E m).

Lemma iter_fixpoint (E : DCPO) (m : M (US E)) :
@iter E m = @bind M (US E) E m (@step_case E (@iter E m)).
Proof.
destruct (@Kleene (M E) (@iterF E m)
 (@iterF_is_continuous E m)) as (Hfix & _).
symmetry.
exact Hfix.
Qed.

(* approximants *)
Definition iter_fuel (E : DCPO) (n : nat) (m : M (US E)) : M E :=
iterate n (bot (c := M E)) (@iterF E m).

Lemma iter_fuel_S (E : DCPO) (n : nat) (m : M (US E)) :
@iter_fuel E (S n) m =
@bind M (US E) E m (@step_case E (@iter_fuel E n m)).
Proof.
reflexivity.
Qed.

Lemma iter_fuel_directed (E : DCPO) (m : M (US E)) :
is_directed (P := M E) (fun x => exists n, x = @iter_fuel E n m).
Proof.
exact (@iterate_directed (M E) (@iterF E m)
 (@iterF_is_monotonic E m)).
Qed.

Lemma iter_is_lub (E : DCPO) (m : M (US E)) :
is_lub (P := M E) (fun x => exists n, x = @iter_fuel E n m)
 (@iter E m).
Proof.
exact (@ffix_is_lub (M E) (@iterF E m)
 (@iterF_is_monotonic E m)).
Qed.

Lemma iter_ret_inl (E : DCPO) :
@iter E (ret M (US E) (inl tt)) = bot.
Proof.
apply (antisym (p := M E)); [ | apply bot_least].
destruct (@iter_is_lub E (ret M (US E) (inl tt))) as (_ & Hmin).
apply Hmin.
intros x (n & Heq); subst.
induction n.
-
 apply refl.
-
 rewrite iter_fuel_S, (ret_left M).
 exact IHn.
Qed.

Lemma iter_ret_inr (E : DCPO) (y : E) :
@iter E (ret M (US E) (inr y)) = ret M E y.
Proof.
rewrite iter_fixpoint, (ret_left M).
reflexivity.
Qed.

(* sequencing and conditional *)
Definition mseq (E : DCPO) (m : M U) (n : M E) : M E :=
@bind M U E m (@of_set unit (M E) (fun _ => n)).

Definition mif (E : DCPO) (c : M B2) (t e : M E) : M E :=
@bind M B2 E c (@of_set bool (M E) (fun b => if b then t else e)).

(* one iteration of a loop *)
Definition while_step (cond : M B2) (body : M U) : M (US U) :=
@bind M B2 (US U) cond
 (@of_set bool (M (US U)) (fun b =>
   if b
   then @bind M U (US U) body
     (@of_set unit (M (US U)) (fun _ => ret M (US U) (inl tt)))
   else ret M (US U) (inr tt))).

Definition while (cond : M B2) (body : M U) : M U :=
@iter U (while_step cond body).

Definition while_fuel (n : nat) (cond : M B2) (body : M U) : M U :=
@iter_fuel U n (while_step cond body).

Lemma while_step_bind (cond : M B2) (body : M U) (rec : M U) :
@bind M (US U) U (while_step cond body) (@step_case U rec) =
@mif U cond (@mseq U body rec) (ret M U tt).
Proof.
unfold while_step, mif, mseq.
rewrite (bind_assoc M).
f_equal.
apply CONT_equal.
extensionality b.
destruct b; cbn.
-
 rewrite (bind_assoc M).
 f_equal.
 apply CONT_equal.
 extensionality u.
 cbn.
 now rewrite (ret_left M).
-
 now rewrite (ret_left M).
Qed.

Lemma while_fixpoint (cond : M B2) (body : M U) :
while cond body =
@mif U cond (@mseq U body (while cond body)) (ret M U tt).
Proof.
unfold while.
etransitivity; [apply iter_fixpoint | ].
apply while_step_bind.
Qed.

Lemma while_fuel_S (n : nat) (cond : M B2) (body : M U) :
while_fuel (S n) cond body =
@mif U cond (@mseq U body (while_fuel n cond body)) (ret M U tt).
Proof.
unfold while_fuel.
rewrite iter_fuel_S.
apply while_step_bind.
Qed.

Lemma while_fuel_directed (cond : M B2) (body : M U) :
is_directed (P := M U) (fun x => exists n, x = while_fuel n cond body).
Proof.
apply iter_fuel_directed.
Qed.

Lemma while_is_lub (cond : M B2) (body : M U) :
is_lub (P := M U) (fun x => exists n, x = while_fuel n cond body)
 (while cond body).
Proof.
apply iter_is_lub.
Qed.

End Iter.

(* morphisms preserve iteration *)
Lemma mmor_step_case (M1 M2 : MONAD) (f : MONAD_MORPHISM M1 M2)
(E : DCPO) (rec : M1 E) :
@Build_CONT (US E) (M2 E)
 (fun x => f E (fonc (@step_case M1 E rec) x))
 (comp_is_continuous (f E) (fonc (@step_case M1 E rec))
  (mmor_continuous f E) (cont (@step_case M1 E rec))) =
@step_case M2 E (f E rec).
Proof.
apply CONT_equal.
extensionality x.
destruct x as [u | y]; cbn; [reflexivity | ].
apply (mmor_ret f).
Qed.

Lemma mmor_iter_fuel (M1 M2 : MONAD) (f : MONAD_MORPHISM M1 M2)
(E : DCPO) (m : M1 (US E)) (n : nat) :
f E (@iter_fuel M1 E n m) = @iter_fuel M2 E n (f (US E) m).
Proof.
induction n.
-
 apply (mmor_strict f).
-
 rewrite !iter_fuel_S.
 etransitivity;
  [apply (@mmor_bind M1 M2 f (US E) E m
    (@step_case M1 E (@iter_fuel M1 E n m))) | ].
 now rewrite mmor_step_case, IHn.
Qed.

Lemma mmor_iter (M1 M2 : MONAD) (f : MONAD_MORPHISM M1 M2)
(E : DCPO) (m : M1 (US E)) :
f E (@iter M1 E m) = @iter M2 E (f (US E) m).
Proof.
destruct (proj1 (@continuous_iff_mono_commutes (M1 E) (M2 E) (f E))
 (mmor_continuous f E)) as (_ & Hc).
specialize (Hc _ _ (@iter_fuel_directed M1 E m)
 (@iter_is_lub M1 E m)).
apply (is_lub_unique _ _ _ Hc).
destruct (@iter_is_lub M2 E (f (US E) m)) as (Hu & Hmin).
split.
-
 intros y (x & (n & Ex) & Ey); subst.
 rewrite mmor_iter_fuel.
 apply Hu.
 now exists n.
-
 intros y Hy.
 apply Hmin.
 intros z (n & Ez); subst.
 rewrite <- mmor_iter_fuel.
 apply Hy.
 exists (@iter_fuel M1 E n m); split; auto.
 now exists n.
Qed.

Lemma mmor_while_step (M1 M2 : MONAD) (f : MONAD_MORPHISM M1 M2)
(cond : M1 B2) (body : M1 U) :
f (US U) (@while_step M1 cond body) =
@while_step M2 (f B2 cond) (f U body).
Proof.
unfold while_step.
etransitivity; [apply (@mmor_bind M1 M2 f B2 (US U)) | ].
f_equal.
apply CONT_equal.
extensionality b.
destruct b; cbn.
-
 etransitivity; [apply (@mmor_bind M1 M2 f U (US U)) | ].
 f_equal.
 apply CONT_equal.
 extensionality u.
 cbn.
 apply (mmor_ret f).
-
 apply (mmor_ret f).
Qed.

Lemma mmor_while (M1 M2 : MONAD) (f : MONAD_MORPHISM M1 M2)
(cond : M1 B2) (body : M1 U) :
f U (@while M1 cond body) = @while M2 (f B2 cond) (f U body).
Proof.
unfold while.
now rewrite mmor_iter, mmor_while_step.
Qed.
