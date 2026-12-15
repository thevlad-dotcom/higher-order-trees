From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export CanonUnique DomainFunctor.

Unset Implicit Arguments.

(* the equation X = (D + nat * X) lifted *)
Section ListEquation.

Variable D : DCPO.

Definition NatD : DCPO := discrete_DCPO nat.

Definition GList : PADM :=
lift_padm (sum_adm (const_adm D) (prod_adm (const_adm NatD) par_adm)).

Local Abbreviation F := (pob GList).
Local Abbreviation Fep := (ar GList).
Local Abbreviation SF X :=
  (sum_fam (const_adm D) (prod_adm (const_adm NatD) par_adm) X).

(* the three forms of the elements of F X *)
Lemma F_forms (X : CPO) (z : F X) :
z = lbot \/ (exists d : D, z = lift (sinl (SF X) d)) \/
exists (n : nat) (x : X), z = lift (sinr (SF X) (n, x)).
Proof.
destruct z as [([ | ] & d) | ]; [ | destruct d as (n & x) | ].
- right. left. now exists d.
- right. right. now exists n, x.
- now left.
Qed.

(* the levels 1 and 2 of the chain *)
Lemma level1_forms (z : F UP) :
z = lbot \/ (exists d : D, z = lift (sinl (SF UP) d)) \/
exists n : nat, z = lift (sinr (SF UP) (n, tt)).
Proof.
destruct (F_forms UP z) as [H | [H | (n & x & H)]]; auto.
right. right. exists n. now destruct x.
Qed.

Lemma level2_forms (z : F (F UP)) :
z = lbot \/ (exists d : D, z = lift (sinl (SF (F UP)) d)) \/
exists (n : nat) (y : F UP), z = lift (sinr (SF (F UP)) (n, y)).
Proof.
exact (F_forms (F UP) z).
Qed.

(* a solution, with its two continuous functions *)
Section Solution.

Variable T : CPO.
Variable f : CONT (F T) T.
Variable g : CONT T (F T).
Hypothesis gf : forall z : F T, fonc g (fonc f z) = z.
Hypothesis fg : forall t : T, fonc f (fonc g t) = t.

Lemma sol_forms (t : T) :
t = fonc f lbot \/ (exists d : D, t = fonc f (lift (sinl (SF T) d))) \/
exists (n : nat) (t' : T), t = fonc f (lift (sinr (SF T) (n, t'))).
Proof.
rewrite <- (fg t).
destruct (F_forms T (fonc g t)) as [H | [(d & H) | (n & x & H)]]; rewrite H.
- now left.
- right. left. now exists d.
- right. right. now exists n, x.
Qed.

Lemma f_injective (z z' : F T) : fonc f z = fonc f z' -> z = z'.
Proof.
intro H. rewrite <- (gf z), <- (gf z'). now rewrite H.
Qed.

(* the three forms exclude each other *)
Lemma sol_forms_excl :
(forall d : D, fonc f lbot <> fonc f (lift (sinl (SF T) d))) /\
(forall (n : nat) (t : T), fonc f lbot <> fonc f (lift (sinr (SF T) (n, t)))) /\
(forall (d : D) (n : nat) (t : T),
   fonc f (lift (sinl (SF T) d)) <> fonc f (lift (sinr (SF T) (n, t)))).
Proof.
repeat split; intros; intro H; apply f_injective in H; discriminate.
Qed.

End Solution.

(* the projections of the chain *)
Local Abbreviation pn := (gpn F Fep).

Lemma proj_bot (n : nat) :
fonc (prj (pn (S n))) (lbot : F (gDn F (S n))) = lbot.
Proof.
reflexivity.
Qed.

Lemma proj_inl (n : nat) (d : D) :
fonc (prj (pn (S n))) (lift (sinl (SF (gDn F (S n))) d) : F (gDn F (S n))) =
lift (sinl (SF (gDn F n)) d).
Proof.
reflexivity.
Qed.

Lemma proj_inr (n m : nat) (y : gDn F (S n)) :
fonc (prj (pn (S n))) (lift (sinr (SF (gDn F (S n))) (m, y)) : F (gDn F (S n))) =
lift (sinr (SF (gDn F n)) (m, fonc (prj (pn n)) y)).
Proof.
reflexivity.
Qed.

End ListEquation.

(* the equation X = [X -> X] lifted *)
Section LambdaEquation.

Definition GLam : PADM := lift_padm (fun_adm par_adm par_padm).

Local Abbreviation F := (pob GLam).
Local Abbreviation Fep := (ar GLam).
Local Abbreviation F1 := (F UP).

(* the function on the one-point domain *)
Definition u1 : CONT UP UP := idC UP.

Lemma level1_lam (z : F1) : z = lbot \/ z = lift u1.
Proof.
destruct z as [h | ]; [right | now left].
f_equal. apply (CONT_equal (A := UP) (B := UP)). extensionality x.
destruct x. now destruct (fonc h tt).
Qed.

(* the three continuous functions on level 1 *)
Definition c_bot : CONT F1 F1 :=
@Build_CONT F1 F1 (fun _ => lbot)
  (cst_is_continuous (P1 := F1) (P2 := F1) lbot).

Definition c_id : CONT F1 F1 := idC F1.

Definition c_up : CONT F1 F1 :=
@Build_CONT F1 F1 (fun _ => lift u1)
  (cst_is_continuous (P1 := F1) (P2 := F1) (lift u1)).

Lemma level1_funs (h : CONT F1 F1) : h = c_bot \/ h = c_id \/ h = c_up.
Proof.
assert (Hm : fonc h lbot <= fonc h (lift u1)).
{ apply (continuous_implies_monotonic _ (cont h)).
  apply (bot_least (c := F1)). }
destruct (level1_lam (fonc h lbot)) as [H0 | H0],
  (level1_lam (fonc h (lift u1))) as [H1 | H1].
- left. apply (CONT_equal (A := F1) (B := F1)). extensionality z.
  destruct (level1_lam z) as [Hz | Hz]; subst z; assumption.
- right. left. apply (CONT_equal (A := F1) (B := F1)). extensionality z.
  destruct (level1_lam z) as [Hz | Hz]; subst z; assumption.
- exfalso. rewrite H0, H1 in Hm.
  destruct Hm as [Habs | (a & b & _ & Habs & _)]; discriminate.
- right. right. apply (CONT_equal (A := F1) (B := F1)). extensionality z.
  destruct (level1_lam z) as [Hz | Hz]; subst z; assumption.
Qed.

Lemma level2_lam (z : F F1) :
z = lbot \/ z = lift c_bot \/ z = lift c_id \/ z = lift c_up.
Proof.
destruct z as [h | ]; [right | now left].
destruct (level1_funs h) as [H | [H | H]]; subst h; auto.
Qed.

(* the pairs of levels 0 and 1 *)
Local Abbreviation p0 := (gpn F Fep 0).
Local Abbreviation p1 := (gpn F Fep 1).

Lemma p0_emb (x : UP) : fonc (emb p0) x = lbot.
Proof.
reflexivity.
Qed.

Lemma p0_prj (z : F1) : fonc (prj p0) z = tt.
Proof.
reflexivity.
Qed.

Lemma p1_emb_bot : fonc (emb p1) lbot = lbot.
Proof.
reflexivity.
Qed.

Lemma p1_emb_up : fonc (emb p1) (lift u1) = lift c_bot.
Proof.
change (lift (fonc (feC UP F1 UP F1 p0 p0) u1) = lift c_bot).
f_equal. apply (CONT_equal (A := F1) (B := F1)). extensionality z.
reflexivity.
Qed.

Lemma p1_prj_bot : fonc (prj p1) lbot = lbot.
Proof.
reflexivity.
Qed.

Lemma p1_prj_up (h : CONT F1 F1) : fonc (prj p1) (lift h) = lift u1.
Proof.
change (lift (fonc (fpC UP F1 UP F1 p0 p0) h) = lift u1).
f_equal. apply (CONT_equal (A := UP) (B := UP)). extensionality x.
destruct x. now destruct (fonc (fonc (fpC UP F1 UP F1 p0 p0) h) tt).
Qed.

End LambdaEquation.
