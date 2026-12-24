From Stdlib Require Import FunctionalExtensionality ProofIrrelevance Arith.
From HO Require Export Adm SumCont.

Unset Implicit Arguments.

(* the pair between products *)
Section ProdEP.

Variables A1 B1 A2 B2 : DCPO.
Variable p1 : EP A1 B1.
Variable p2 : EP A2 B2.

Definition pe (z : A1 * A2) : B1 * B2 :=
(fonc (emb p1) (fst z), fonc (emb p2) (snd z)).

Definition pp (z : B1 * B2) : A1 * A2 :=
(fonc (prj p1) (fst z), fonc (prj p2) (snd z)).

Lemma pe_continuous :
is_continuous (P1 := PROD_DCPO A1 A2) (P2 := PROD_DCPO B1 B2) pe.
Proof.
apply (pairing_is_continuous (PROD_DCPO A1 A2) B1 B2).
- exact (comp_is_continuous (P1 := PROD_DCPO A1 A2) (P2 := A1) (P3 := B1)
    (fonc (emb p1)) fst (cont (emb p1)) (fst_is_continuous A1 A2)).
- exact (comp_is_continuous (P1 := PROD_DCPO A1 A2) (P2 := A2) (P3 := B2)
    (fonc (emb p2)) snd (cont (emb p2)) (snd_is_continuous A1 A2)).
Qed.

Lemma pp_continuous :
is_continuous (P1 := PROD_DCPO B1 B2) (P2 := PROD_DCPO A1 A2) pp.
Proof.
apply (pairing_is_continuous (PROD_DCPO B1 B2) A1 A2).
- exact (comp_is_continuous (P1 := PROD_DCPO B1 B2) (P2 := B1) (P3 := A1)
    (fonc (prj p1)) fst (cont (prj p1)) (fst_is_continuous B1 B2)).
- exact (comp_is_continuous (P1 := PROD_DCPO B1 B2) (P2 := B2) (P3 := A2)
    (fonc (prj p2)) snd (cont (prj p2)) (snd_is_continuous B1 B2)).
Qed.

Definition peC : CONT (PROD_DCPO A1 A2) (PROD_DCPO B1 B2) :=
@Build_CONT (PROD_DCPO A1 A2) (PROD_DCPO B1 B2) pe pe_continuous.

Definition ppC : CONT (PROD_DCPO B1 B2) (PROD_DCPO A1 A2) :=
@Build_CONT (PROD_DCPO B1 B2) (PROD_DCPO A1 A2) pp pp_continuous.

Lemma prod_prj_emb (z : PROD_DCPO A1 A2) : fonc ppC (fonc peC z) = z.
Proof.
destruct z as (x & y). unfold ppC, peC, pp, pe. cbn.
now rewrite !prj_emb.
Qed.

Lemma prod_emb_prj (z : PROD_DCPO B1 B2) : fonc peC (fonc ppC z) <= z.
Proof.
destruct z as (x & y). split; apply emb_prj.
Qed.

Definition prod_ep : EP (PROD_DCPO A1 A2) (PROD_DCPO B1 B2) :=
{| emb := peC; prj := ppC;
   prj_emb := prod_prj_emb; emb_prj := prod_emb_prj |}.

End ProdEP.

(* two continuous functions, on the products *)
Section PMap.

Variables A1 B1 A2 B2 : DCPO.
Variable f1 : CONT A1 B1.
Variable f2 : CONT A2 B2.

Definition pm (z : A1 * A2) : B1 * B2 := (fonc f1 (fst z), fonc f2 (snd z)).

Lemma pm_continuous :
is_continuous (P1 := PROD_DCPO A1 A2) (P2 := PROD_DCPO B1 B2) pm.
Proof.
apply (pairing_is_continuous (PROD_DCPO A1 A2) B1 B2).
- exact (comp_is_continuous (P1 := PROD_DCPO A1 A2) (P2 := A1) (P3 := B1)
    (fonc f1) fst (cont f1) (fst_is_continuous A1 A2)).
- exact (comp_is_continuous (P1 := PROD_DCPO A1 A2) (P2 := A2) (P3 := B2)
    (fonc f2) snd (cont f2) (snd_is_continuous A1 A2)).
Qed.

Definition pmC : CONT (PROD_DCPO A1 A2) (PROD_DCPO B1 B2) :=
@Build_CONT (PROD_DCPO A1 A2) (PROD_DCPO B1 B2) pm pm_continuous.

End PMap.

(* products of admissible constructions are admissible *)
Section ProdAdm.

Variables G1 G2 : ADM0.

Definition prod_ob (X : CPO) : DCPO := PROD_DCPO (ob G1 X) (ob G2 X).

Definition prod_ar (X Y : CPO) (p : EP X Y) : EP (prod_ob X) (prod_ob Y) :=
prod_ep (ob G1 X) (ob G1 Y) (ob G2 X) (ob G2 Y) (ar G1 X Y p) (ar G2 X Y p).

Lemma prod_ar_id (X : CPO) : prod_ar X X (ep_id X) = ep_id (prod_ob X).
Proof.
apply EP_equal. apply CONT_equal. extensionality z. destruct z as (x & y).
change ((fonc (emb (ar G1 X X (ep_id X))) x,
         fonc (emb (ar G2 X X (ep_id X))) y) = (x, y)).
rewrite (ar_id G1 X), (ar_id G2 X). reflexivity.
Qed.

Lemma prod_ar_comp (X Y Z : CPO) (p : EP X Y) (q : EP Y Z) :
ep_comp (prod_ob X) (prod_ob Y) (prod_ob Z) (prod_ar X Y p) (prod_ar Y Z q) =
prod_ar X Z (ep_comp X Y Z p q).
Proof.
apply EP_equal. apply CONT_equal. extensionality z. destruct z as (x & y).
change ((fonc (emb (ar G1 Y Z q)) (fonc (emb (ar G1 X Y p)) x),
         fonc (emb (ar G2 Y Z q)) (fonc (emb (ar G2 X Y p)) y)) =
        (fonc (emb (ar G1 X Z (ep_comp X Y Z p q))) x,
         fonc (emb (ar G2 X Z (ep_comp X Y Z p q))) y)).
rewrite <- (ar_comp G1 X Y Z p q), <- (ar_comp G2 X Y Z p q).
reflexivity.
Qed.

Lemma prod_ar_lub (X : CPO) (Y : nat -> CPO) (q : forall n, EP (Y n) X) :
(forall n k x, Nat.le n k ->
   fonc (emb (q n)) (fonc (prj (q n)) x) <=
   fonc (emb (q k)) (fonc (prj (q k)) x)) ->
(forall x, is_lub (fun y => exists n,
   y = fonc (emb (q n)) (fonc (prj (q n)) x)) x) ->
forall u : prod_ob X, is_lub (fun y => exists n,
   y = fonc (emb (prod_ar (Y n) X (q n)))
         (fonc (prj (prod_ar (Y n) X (q n))) u)) u.
Proof.
intros Hle Hlub u. split.
- intros y (n & Hy). subst y. apply (emb_prj (prod_ar (Y n) X (q n)) u).
- intros w Hw. destruct u as (u1 & u2), w as (w1 & w2). split.
  + apply (proj2 (ar_lub G1 X Y q Hle Hlub u1)).
    intros y (n & Hy). subst y.
    exact (proj1 (Hw _ (ex_intro _ n eq_refl))).
  + apply (proj2 (ar_lub G2 X Y q Hle Hlub u2)).
    intros y (n & Hy). subst y.
    exact (proj2 (Hw _ (ex_intro _ n eq_refl))).
Qed.

(* the action on endofunctions, componentwise *)
Definition prod_endo (X : CPO) (h : CONT X X) : CONT (prod_ob X) (prod_ob X) :=
pmC (ob G1 X) (ob G1 X) (ob G2 X) (ob G2 X) (endo G1 X h) (endo G2 X h).

Lemma prod_endo_id (X : CPO) : prod_endo X (idC X) = idC (prod_ob X).
Proof.
apply CONT_equal. extensionality z. destruct z as (x & y).
change ((fonc (endo G1 X (idC X)) x, fonc (endo G2 X (idC X)) y) = (x, y)).
rewrite (endo_id G1 X), (endo_id G2 X). reflexivity.
Qed.

Lemma prod_endo_mono (X : CPO) (h h' : CONT X X) :
(forall x, fonc h x <= fonc h' x) ->
forall u, fonc (prod_endo X h) u <= fonc (prod_endo X h') u.
Proof.
intros H (x & y). split; [exact (endo_mono G1 X h h' H x) |
  exact (endo_mono G2 X h h' H y)].
Qed.

Lemma prod_endo_round (X Y : CPO) (q : EP Y X) :
prod_endo X (ccomp (emb q) (prj q)) =
ccomp (emb (prod_ar Y X q)) (prj (prod_ar Y X q)).
Proof.
unfold prod_endo. rewrite (endo_round G1 X Y q), (endo_round G2 X Y q).
apply CONT_equal. extensionality z. destruct z as (x & y). reflexivity.
Qed.

Definition prod_adm0 : ADM0 :=
{| ob := prod_ob; ar := prod_ar; ar_id := prod_ar_id; ar_comp := prod_ar_comp;
   ar_lub := prod_ar_lub; endo := prod_endo; endo_id := prod_endo_id;
   endo_mono := prod_endo_mono; endo_round := prod_endo_round |}.

End ProdAdm.

(* the pair between sums *)
Section SumEP.

Variables A1 B1 A2 B2 : DCPO.
Variable p1 : EP A1 B1.
Variable p2 : EP A2 B2.

Definition se (z : A1 + A2) : B1 + B2 :=
sum_case A1 A2 (SUM_DCPO B1 B2)
  (fun x => inl (fonc (emb p1) x)) (fun y => inr (fonc (emb p2) y)) z.

Definition sp (z : B1 + B2) : A1 + A2 :=
sum_case B1 B2 (SUM_DCPO A1 A2)
  (fun x => inl (fonc (prj p1) x)) (fun y => inr (fonc (prj p2) y)) z.

Lemma se_continuous :
is_continuous (P1 := SUM_DCPO A1 A2) (P2 := SUM_DCPO B1 B2) se.
Proof.
apply (sum_case_is_continuous A1 A2 (SUM_DCPO B1 B2)).
- exact (comp_is_continuous (P1 := A1) (P2 := B1) (P3 := SUM_DCPO B1 B2)
    inl (fonc (emb p1)) (inl_is_continuous B1 B2) (cont (emb p1))).
- exact (comp_is_continuous (P1 := A2) (P2 := B2) (P3 := SUM_DCPO B1 B2)
    inr (fonc (emb p2)) (inr_is_continuous B1 B2) (cont (emb p2))).
Qed.

Lemma sp_continuous :
is_continuous (P1 := SUM_DCPO B1 B2) (P2 := SUM_DCPO A1 A2) sp.
Proof.
apply (sum_case_is_continuous B1 B2 (SUM_DCPO A1 A2)).
- exact (comp_is_continuous (P1 := B1) (P2 := A1) (P3 := SUM_DCPO A1 A2)
    inl (fonc (prj p1)) (inl_is_continuous A1 A2) (cont (prj p1))).
- exact (comp_is_continuous (P1 := B2) (P2 := A2) (P3 := SUM_DCPO A1 A2)
    inr (fonc (prj p2)) (inr_is_continuous A1 A2) (cont (prj p2))).
Qed.

Definition seC : CONT (SUM_DCPO A1 A2) (SUM_DCPO B1 B2) :=
@Build_CONT (SUM_DCPO A1 A2) (SUM_DCPO B1 B2) se se_continuous.

Definition spC : CONT (SUM_DCPO B1 B2) (SUM_DCPO A1 A2) :=
@Build_CONT (SUM_DCPO B1 B2) (SUM_DCPO A1 A2) sp sp_continuous.

Lemma sum_prj_emb (z : SUM_DCPO A1 A2) : fonc spC (fonc seC z) = z.
Proof.
destruct z as [x | y]; unfold spC, seC, sp, se, sum_case; cbn;
  now rewrite prj_emb.
Qed.

Lemma sum_emb_prj (z : SUM_DCPO B1 B2) : fonc seC (fonc spC z) <= z.
Proof.
destruct z as [x | y]; apply emb_prj.
Qed.

Definition sum_ep : EP (SUM_DCPO A1 A2) (SUM_DCPO B1 B2) :=
{| emb := seC; prj := spC;
   prj_emb := sum_prj_emb; emb_prj := sum_emb_prj |}.

End SumEP.

(* two continuous functions, on the sums *)
Section SMap.

Variables A1 B1 A2 B2 : DCPO.
Variable f1 : CONT A1 B1.
Variable f2 : CONT A2 B2.

Definition sm (z : A1 + A2) : B1 + B2 :=
sum_case A1 A2 (SUM_DCPO B1 B2)
  (fun x => inl (fonc f1 x)) (fun y => inr (fonc f2 y)) z.

Lemma sm_continuous :
is_continuous (P1 := SUM_DCPO A1 A2) (P2 := SUM_DCPO B1 B2) sm.
Proof.
apply (sum_case_is_continuous A1 A2 (SUM_DCPO B1 B2)).
- exact (comp_is_continuous (P1 := A1) (P2 := B1) (P3 := SUM_DCPO B1 B2)
    inl (fonc f1) (inl_is_continuous B1 B2) (cont f1)).
- exact (comp_is_continuous (P1 := A2) (P2 := B2) (P3 := SUM_DCPO B1 B2)
    inr (fonc f2) (inr_is_continuous B1 B2) (cont f2)).
Qed.

Definition smC : CONT (SUM_DCPO A1 A2) (SUM_DCPO B1 B2) :=
@Build_CONT (SUM_DCPO A1 A2) (SUM_DCPO B1 B2) sm sm_continuous.

End SMap.

(* sums of admissible constructions are admissible *)
Section SumAdm.

Variables G1 G2 : ADM0.

Definition sum_ob (X : CPO) : DCPO := SUM_DCPO (ob G1 X) (ob G2 X).

Definition sum_ar (X Y : CPO) (p : EP X Y) : EP (sum_ob X) (sum_ob Y) :=
sum_ep (ob G1 X) (ob G1 Y) (ob G2 X) (ob G2 Y) (ar G1 X Y p) (ar G2 X Y p).

Lemma sum_ar_id (X : CPO) : sum_ar X X (ep_id X) = ep_id (sum_ob X).
Proof.
apply EP_equal. apply CONT_equal. extensionality z. destruct z as [x | y].
- change (inl (fonc (emb (ar G1 X X (ep_id X))) x) =
    (inl x : ob G1 X + ob G2 X)).
  now rewrite (ar_id G1 X).
- change (inr (fonc (emb (ar G2 X X (ep_id X))) y) =
    (inr y : ob G1 X + ob G2 X)).
  now rewrite (ar_id G2 X).
Qed.

Lemma sum_ar_comp (X Y Z : CPO) (p : EP X Y) (q : EP Y Z) :
ep_comp (sum_ob X) (sum_ob Y) (sum_ob Z) (sum_ar X Y p) (sum_ar Y Z q) =
sum_ar X Z (ep_comp X Y Z p q).
Proof.
apply EP_equal. apply CONT_equal. extensionality z. destruct z as [x | y].
- change (inl (fonc (emb (ar G1 Y Z q)) (fonc (emb (ar G1 X Y p)) x)) =
    (inl (fonc (emb (ar G1 X Z (ep_comp X Y Z p q))) x)
      : ob G1 Z + ob G2 Z)).
  now rewrite <- (ar_comp G1 X Y Z p q).
- change (inr (fonc (emb (ar G2 Y Z q)) (fonc (emb (ar G2 X Y p)) y)) =
    (inr (fonc (emb (ar G2 X Z (ep_comp X Y Z p q))) y)
      : ob G1 Z + ob G2 Z)).
  now rewrite <- (ar_comp G2 X Y Z p q).
Qed.

Lemma sum_ar_lub (X : CPO) (Y : nat -> CPO) (q : forall n, EP (Y n) X) :
(forall n k x, Nat.le n k ->
   fonc (emb (q n)) (fonc (prj (q n)) x) <=
   fonc (emb (q k)) (fonc (prj (q k)) x)) ->
(forall x, is_lub (fun y => exists n,
   y = fonc (emb (q n)) (fonc (prj (q n)) x)) x) ->
forall u : sum_ob X, is_lub (fun y => exists n,
   y = fonc (emb (sum_ar (Y n) X (q n)))
         (fonc (prj (sum_ar (Y n) X (q n))) u)) u.
Proof.
intros Hle Hlub u. split.
- intros y (n & Hy). subst y. apply (emb_prj (sum_ar (Y n) X (q n)) u).
- intros w Hw. destruct u as [u1 | u2].
  + destruct w as [w1 | w2].
    * apply (proj2 (ar_lub G1 X Y q Hle Hlub u1)).
      intros y (n & Hy). subst y.
      exact (Hw _ (ex_intro _ n eq_refl)).
    * exact (Hw _ (ex_intro _ 0 eq_refl)).
  + destruct w as [w1 | w2].
    * exact (Hw _ (ex_intro _ 0 eq_refl)).
    * apply (proj2 (ar_lub G2 X Y q Hle Hlub u2)).
      intros y (n & Hy). subst y.
      exact (Hw _ (ex_intro _ n eq_refl)).
Qed.

(* the action on endofunctions, on each side *)
Definition sum_endo (X : CPO) (h : CONT X X) : CONT (sum_ob X) (sum_ob X) :=
smC (ob G1 X) (ob G1 X) (ob G2 X) (ob G2 X) (endo G1 X h) (endo G2 X h).

Lemma sum_endo_id (X : CPO) : sum_endo X (idC X) = idC (sum_ob X).
Proof.
apply CONT_equal. extensionality z. destruct z as [x | y].
- change (inl (fonc (endo G1 X (idC X)) x) = (inl x : ob G1 X + ob G2 X)).
  now rewrite (endo_id G1 X).
- change (inr (fonc (endo G2 X (idC X)) y) = (inr y : ob G1 X + ob G2 X)).
  now rewrite (endo_id G2 X).
Qed.

Lemma sum_endo_mono (X : CPO) (h h' : CONT X X) :
(forall x, fonc h x <= fonc h' x) ->
forall u, fonc (sum_endo X h) u <= fonc (sum_endo X h') u.
Proof.
intros H [x | y]; [exact (endo_mono G1 X h h' H x) |
  exact (endo_mono G2 X h h' H y)].
Qed.

Lemma sum_endo_round (X Y : CPO) (q : EP Y X) :
sum_endo X (ccomp (emb q) (prj q)) =
ccomp (emb (sum_ar Y X q)) (prj (sum_ar Y X q)).
Proof.
unfold sum_endo. rewrite (endo_round G1 X Y q), (endo_round G2 X Y q).
apply CONT_equal. extensionality z. destruct z as [x | y]; reflexivity.
Qed.

Definition sum_adm0 : ADM0 :=
{| ob := sum_ob; ar := sum_ar; ar_id := sum_ar_id; ar_comp := sum_ar_comp;
   ar_lub := sum_ar_lub; endo := sum_endo; endo_id := sum_endo_id;
   endo_mono := sum_endo_mono; endo_round := sum_endo_round |}.

End SumAdm.

Lemma lift_continuous (D : DCPO) :
is_continuous (P1 := D) (P2 := LIFT_DCPO D) lift.
Proof.
apply mono_commutes_implies_continuous.
- intros x y H. now apply (lift_le_lift D).
- intros S s Hd Hl. split.
  + intros y (x & Hx & Hy). subst y.
    apply (lift_le_lift D). now apply (proj1 Hl).
  + intros w Hw.
    assert (Hne := proj1 Hd). apply not_empty_member in Hne.
    destruct Hne as (x0 & Hx0).
    destruct (lift_le_inv D x0 w (Hw _ (ex_intro _ x0 (conj Hx0 eq_refl))))
      as (w' & Hw' & _). subst w.
    apply (lift_le_lift D). apply (proj2 Hl). intros x Hx.
    apply (lift_le_lift D). exact (Hw _ (ex_intro _ x (conj Hx eq_refl))).
Qed.

(* a continuous function, on the lifts *)
Section LiftMap.

Variables A B : DCPO.
Variable f : CONT A B.

Definition lmap_fun (o : LIFT A) : LIFT B :=
match o with lift a => lift (fonc f a) | lbot => lbot end.

Lemma lmap_continuous :
is_continuous (P1 := LIFT_DCPO A) (P2 := LIFT_DCPO B) lmap_fun.
Proof.
exact (sext_continuous A (LIFT_CPO B) (fun a => lift (fonc f a))
  (comp_is_continuous (P1 := A) (P2 := B) (P3 := LIFT_DCPO B)
     lift (fonc f) (lift_continuous B) (cont f))).
Qed.

Definition lmap : CONT (LIFT_CPO A) (LIFT_CPO B) :=
@Build_CONT (LIFT_CPO A) (LIFT_CPO B) lmap_fun lmap_continuous.

End LiftMap.

(* the pair between lifts *)
Section LiftEP.

Variables A B : DCPO.
Variable p : EP A B.

Lemma lift_prj_emb (o : LIFT_DCPO A) :
fonc (lmap B A (prj p)) (fonc (lmap A B (emb p)) o) = o.
Proof.
destruct o as [x|]; [ | reflexivity].
change (lift (fonc (prj p) (fonc (emb p) x)) = lift x).
now rewrite prj_emb.
Qed.

Lemma lift_emb_prj (o : LIFT_DCPO B) :
fonc (lmap A B (emb p)) (fonc (lmap B A (prj p)) o) <= o.
Proof.
destruct o as [y|]; [ | apply refl].
apply (lift_le_lift B). apply emb_prj.
Qed.

Definition lift_ep : EP (LIFT_DCPO A) (LIFT_DCPO B) :=
{| emb := lmap A B (emb p); prj := lmap B A (prj p);
   prj_emb := lift_prj_emb; emb_prj := lift_emb_prj |}.

End LiftEP.

(* the lift of an admissible construction is admissible, with a least element *)
Section LiftAdm.

Variable G : ADM0.

Definition lift_ob (X : CPO) : DCPO := LIFT_DCPO (ob G X).

Definition lift_ar (X Y : CPO) (p : EP X Y) : EP (lift_ob X) (lift_ob Y) :=
lift_ep (ob G X) (ob G Y) (ar G X Y p).

Lemma lift_ar_id (X : CPO) : lift_ar X X (ep_id X) = ep_id (lift_ob X).
Proof.
apply EP_equal. apply CONT_equal. extensionality o. destruct o as [x|];
  [ | reflexivity].
change (lift (fonc (emb (ar G X X (ep_id X))) x) = lift x).
now rewrite (ar_id G X).
Qed.

Lemma lift_ar_comp (X Y Z : CPO) (p : EP X Y) (q : EP Y Z) :
ep_comp (lift_ob X) (lift_ob Y) (lift_ob Z) (lift_ar X Y p) (lift_ar Y Z q) =
lift_ar X Z (ep_comp X Y Z p q).
Proof.
apply EP_equal. apply CONT_equal. extensionality o. destruct o as [x|];
  [ | reflexivity].
change (lift (fonc (emb (ar G Y Z q)) (fonc (emb (ar G X Y p)) x)) =
  lift (fonc (emb (ar G X Z (ep_comp X Y Z p q))) x)).
now rewrite <- (ar_comp G X Y Z p q).
Qed.

Lemma lift_ar_lub (X : CPO) (Y : nat -> CPO) (q : forall n, EP (Y n) X) :
(forall n k x, Nat.le n k ->
   fonc (emb (q n)) (fonc (prj (q n)) x) <=
   fonc (emb (q k)) (fonc (prj (q k)) x)) ->
(forall x, is_lub (fun y => exists n,
   y = fonc (emb (q n)) (fonc (prj (q n)) x)) x) ->
forall u : lift_ob X, is_lub (fun y => exists n,
   y = fonc (emb (lift_ar (Y n) X (q n)))
         (fonc (prj (lift_ar (Y n) X (q n))) u)) u.
Proof.
intros Hle Hlub u. split.
- intros y (n & Hy). subst y. apply (emb_prj (lift_ar (Y n) X (q n)) u).
- intros w Hw. destruct u as [v|]; [ | apply (bot_least (c := LIFT_CPO (ob G X)))].
  destruct (lift_le_inv (ob G X) _ w (Hw _ (ex_intro _ 0 eq_refl)))
    as (w' & Hw' & _). subst w.
  apply (lift_le_lift (ob G X)).
  apply (proj2 (ar_lub G X Y q Hle Hlub v)).
  intros y (n & Hy). subst y.
  apply (lift_le_lift (ob G X)).
  exact (Hw _ (ex_intro _ n eq_refl)).
Qed.

(* the action on endofunctions, under the lift *)
Definition lift_endo (X : CPO) (h : CONT X X) : CONT (lift_ob X) (lift_ob X) :=
lmap (ob G X) (ob G X) (endo G X h).

Lemma lift_endo_id (X : CPO) : lift_endo X (idC X) = idC (lift_ob X).
Proof.
apply CONT_equal. extensionality o. destruct o as [x|]; [ | reflexivity].
change (lift (fonc (endo G X (idC X)) x) = lift x).
now rewrite (endo_id G X).
Qed.

Lemma lift_endo_mono (X : CPO) (h h' : CONT X X) :
(forall x, fonc h x <= fonc h' x) ->
forall u, fonc (lift_endo X h) u <= fonc (lift_endo X h') u.
Proof.
intros H [x|]; [ | apply refl].
apply (lift_le_lift (ob G X)). exact (endo_mono G X h h' H x).
Qed.

Lemma lift_endo_round (X Y : CPO) (q : EP Y X) :
lift_endo X (ccomp (emb q) (prj q)) =
ccomp (emb (lift_ar Y X q)) (prj (lift_ar Y X q)).
Proof.
unfold lift_endo. rewrite (endo_round G X Y q).
apply CONT_equal. extensionality o. destruct o as [x|]; reflexivity.
Qed.

Definition lift_adm0 : ADM0 :=
{| ob := lift_ob; ar := lift_ar; ar_id := lift_ar_id; ar_comp := lift_ar_comp;
   ar_lub := lift_ar_lub; endo := lift_endo; endo_id := lift_endo_id;
   endo_mono := lift_endo_mono; endo_round := lift_endo_round |}.

Definition lift_padm0 : PADM0 :=
{| pa0 := lift_adm0; pab0 := fun X : CPO => lbot;
   pab_least0 := fun (X : CPO) (x : lift_ob X) =>
     bot_least (c := LIFT_CPO (ob G X)) x |}.

End LiftAdm.

(* the pair between sums of families *)
Section FamEP.

Variable I : Type.
Variables L L' : I -> DCPO.
Variable p : forall i, EP (L i) (L' i).

Lemma fam_prj_emb (z : SG_DCPO I L) :
fonc (sgmap I (fun i => L' i) (fun i => L i) (fun i => prj (p i)))
  (fonc (sgmap I (fun i => L i) (fun i => L' i) (fun i => emb (p i))) z) = z.
Proof.
destruct z as (i & x).
change (sg I (fun i => L i) i (fonc (prj (p i)) (fonc (emb (p i)) x)) =
  sg I (fun i => L i) i x).
now rewrite prj_emb.
Qed.

Lemma fam_emb_prj (z : SG_DCPO I L') :
fonc (sgmap I (fun i => L i) (fun i => L' i) (fun i => emb (p i)))
  (fonc (sgmap I (fun i => L' i) (fun i => L i) (fun i => prj (p i))) z) <= z.
Proof.
destruct z as (i & y).
apply (sg_le_same I (fun i => L' i) i). apply emb_prj.
Qed.

Definition fam_ep : EP (SG_DCPO I L) (SG_DCPO I L') :=
{| emb := sgmap I (fun i => L i) (fun i => L' i) (fun i => emb (p i));
   prj := sgmap I (fun i => L' i) (fun i => L i) (fun i => prj (p i));
   prj_emb := fam_prj_emb; emb_prj := fam_emb_prj |}.

End FamEP.

(* the sum of a family of admissible constructions is admissible *)
Section FamAdm.

Variable I : Type.
Variable G : I -> ADM0.

Definition fam_ob (X : CPO) : DCPO := SG_DCPO I (fun i => ob (G i) X).

Definition fam_ar (X Y : CPO) (p : EP X Y) : EP (fam_ob X) (fam_ob Y) :=
fam_ep I (fun i => ob (G i) X) (fun i => ob (G i) Y) (fun i => ar (G i) X Y p).

Lemma fam_ar_id (X : CPO) : fam_ar X X (ep_id X) = ep_id (fam_ob X).
Proof.
apply EP_equal. apply CONT_equal. extensionality z. destruct z as (i & x).
change (sg I (fun i => ob (G i) X) i
    (fonc (emb (ar (G i) X X (ep_id X))) x) =
  sg I (fun i => ob (G i) X) i x).
now rewrite (ar_id (G i) X).
Qed.

Lemma fam_ar_comp (X Y Z : CPO) (p : EP X Y) (q : EP Y Z) :
ep_comp (fam_ob X) (fam_ob Y) (fam_ob Z) (fam_ar X Y p) (fam_ar Y Z q) =
fam_ar X Z (ep_comp X Y Z p q).
Proof.
apply EP_equal. apply CONT_equal. extensionality z. destruct z as (i & x).
change (sg I (fun i => ob (G i) Z) i
    (fonc (emb (ar (G i) Y Z q)) (fonc (emb (ar (G i) X Y p)) x)) =
  sg I (fun i => ob (G i) Z) i
    (fonc (emb (ar (G i) X Z (ep_comp X Y Z p q))) x)).
now rewrite <- (ar_comp (G i) X Y Z p q).
Qed.

Lemma fam_ar_lub (X : CPO) (Y : nat -> CPO) (q : forall n, EP (Y n) X) :
(forall n k x, Nat.le n k ->
   fonc (emb (q n)) (fonc (prj (q n)) x) <=
   fonc (emb (q k)) (fonc (prj (q k)) x)) ->
(forall x, is_lub (fun y => exists n,
   y = fonc (emb (q n)) (fonc (prj (q n)) x)) x) ->
forall u : fam_ob X, is_lub (fun y => exists n,
   y = fonc (emb (fam_ar (Y n) X (q n)))
         (fonc (prj (fam_ar (Y n) X (q n))) u)) u.
Proof.
intros Hle Hlub u. split.
- intros y (n & Hy). subst y. apply (emb_prj (fam_ar (Y n) X (q n)) u).
- intros w Hw. destruct u as (i & v).
  destruct (sg_le_inv_l I (fun i => ob (G i) X) i _ w
    (Hw _ (ex_intro _ 0 eq_refl))) as (w' & Hw' & _). subst w.
  apply (sg_le_same I (fun i => ob (G i) X) i).
  apply (proj2 (ar_lub (G i) X Y q Hle Hlub v)).
  intros y (n & Hy). subst y.
  apply (sg_le_same I (fun i => ob (G i) X) i).
  exact (Hw _ (ex_intro _ n eq_refl)).
Qed.

(* the action on endofunctions, on each summand *)
Definition fam_endo (X : CPO) (h : CONT X X) : CONT (fam_ob X) (fam_ob X) :=
sgmap I (fun i => ob (G i) X) (fun i => ob (G i) X) (fun i => endo (G i) X h).

Lemma fam_endo_id (X : CPO) : fam_endo X (idC X) = idC (fam_ob X).
Proof.
apply CONT_equal. extensionality z. destruct z as (i & x).
change (sg I (fun i => ob (G i) X) i (fonc (endo (G i) X (idC X)) x) =
  sg I (fun i => ob (G i) X) i x).
now rewrite (endo_id (G i) X).
Qed.

Lemma fam_endo_mono (X : CPO) (h h' : CONT X X) :
(forall x, fonc h x <= fonc h' x) ->
forall u, fonc (fam_endo X h) u <= fonc (fam_endo X h') u.
Proof.
intros H (i & x).
apply (sg_le_same I (fun i => ob (G i) X) i).
exact (endo_mono (G i) X h h' H x).
Qed.

Lemma fam_endo_round (X Y : CPO) (q : EP Y X) :
fam_endo X (ccomp (emb q) (prj q)) =
ccomp (emb (fam_ar Y X q)) (prj (fam_ar Y X q)).
Proof.
apply CONT_equal. extensionality z. destruct z as (i & x).
change (sg I (fun i => ob (G i) X) i
    (fonc (endo (G i) X (ccomp (emb q) (prj q))) x) =
  sg I (fun i => ob (G i) X) i
    (fonc (ccomp (emb (ar (G i) Y X q)) (prj (ar (G i) Y X q))) x)).
now rewrite (endo_round (G i) X Y q).
Qed.

Definition fam_adm0 : ADM0 :=
{| ob := fam_ob; ar := fam_ar; ar_id := fam_ar_id; ar_comp := fam_ar_comp;
   ar_lub := fam_ar_lub; endo := fam_endo; endo_id := fam_endo_id;
   endo_mono := fam_endo_mono; endo_round := fam_endo_round |}.

End FamAdm.
