From Stdlib Require Import FunctionalExtensionality ProofIrrelevance Arith.
From Domain Require Export FunSpace.
From HO Require Export Cone.

Unset Implicit Arguments.

(* an increasing sequence is directed *)
Lemma seq_directed {P : Poset} (f : nat -> P) :
(forall n k, Nat.le n k -> f n <= f k) ->
is_directed (fun y => exists n, y = f n).
Proof.
intro H. split.
- rewrite not_empty_member. exists (f 0). now exists 0.
- intros y z (n & Hy) (m & Hz). subst.
  exists (f (Nat.max n m)). split; [now exists (Nat.max n m) | ].
  split; apply H; [apply Nat.le_max_l | apply Nat.le_max_r].
Qed.

(* a pair with a smaller round trip factors through one with a larger *)
Section Factor.

Variables Y1 Y2 X : DCPO.
Variable q1 : EP Y1 X.
Variable q2 : EP Y2 X.

Hypothesis Hle : forall x,
  fonc (emb q1) (fonc (prj q1) x) <= fonc (emb q2) (fonc (prj q2) x).

Lemma fac_prj_emb (y : Y1) :
fonc (ccomp (prj q1) (emb q2)) (fonc (ccomp (prj q2) (emb q1)) y) = y.
Proof.
change (fonc (prj q1) (fonc (emb q2) (fonc (prj q2) (fonc (emb q1) y))) = y).
apply antisym.
- apply (trans _ (fonc (prj q1) (fonc (emb q1) y))).
  + apply (prj_mono _ _ q1). apply emb_prj.
  + rewrite prj_emb. apply refl.
- assert (H := Hle (fonc (emb q1) y)). rewrite prj_emb in H.
  apply (prj_mono _ _ q1) in H. now rewrite prj_emb in H.
Qed.

Lemma fac_emb_prj (z : Y2) :
fonc (ccomp (prj q2) (emb q1)) (fonc (ccomp (prj q1) (emb q2)) z) <= z.
Proof.
change (fonc (prj q2) (fonc (emb q1) (fonc (prj q1) (fonc (emb q2) z))) <= z).
apply (trans _ (fonc (prj q2) (fonc (emb q2) z))).
- apply (prj_mono _ _ q2).
  apply (trans _ (fonc (emb q2) (fonc (prj q2) (fonc (emb q2) z))));
    [apply Hle | rewrite prj_emb; apply refl].
- rewrite prj_emb. apply refl.
Qed.

Definition fac : EP Y1 Y2 :=
{| emb := ccomp (prj q2) (emb q1); prj := ccomp (prj q1) (emb q2);
   prj_emb := fac_prj_emb; emb_prj := fac_emb_prj |}.

Lemma fac_comp : ep_comp Y1 Y2 X fac q2 = q1.
Proof.
apply EP_equal. apply CONT_equal. extensionality y.
change (fonc (emb q2) (fonc (prj q2) (fonc (emb q1) y)) = fonc (emb q1) y).
apply antisym; [apply emb_prj | ].
assert (H := Hle (fonc (emb q1) y)). now rewrite prj_emb in H.
Qed.

End Factor.

(* constructions on CPOs to which the general theorem applies *)
Record ADM0 : Type := {
  ob : CPO -> DCPO;
  ar : forall X Y : CPO, EP X Y -> EP (ob X) (ob Y);
  ar_id : forall X : CPO, ar X X (ep_id X) = ep_id (ob X);
  ar_comp : forall (X Y Z : CPO) (p : EP X Y) (q : EP Y Z),
    ep_comp (ob X) (ob Y) (ob Z) (ar X Y p) (ar Y Z q) =
    ar X Z (ep_comp X Y Z p q);
  ar_lub : forall (X : CPO) (Y : nat -> CPO) (q : forall n, EP (Y n) X),
    (forall n k x, Nat.le n k ->
       fonc (emb (q n)) (fonc (prj (q n)) x) <=
       fonc (emb (q k)) (fonc (prj (q k)) x)) ->
    (forall x, is_lub (fun y => exists n,
       y = fonc (emb (q n)) (fonc (prj (q n)) x)) x) ->
    forall u : ob X, is_lub (fun y => exists n,
       y = fonc (emb (ar (Y n) X (q n))) (fonc (prj (ar (Y n) X (q n))) u)) u;
  endo : forall X : CPO, CONT X X -> CONT (ob X) (ob X);
  endo_id : forall X : CPO, endo X (idC X) = idC (ob X);
  endo_mono : forall (X : CPO) (h h' : CONT X X),
    (forall x, fonc h x <= fonc h' x) ->
    forall u, fonc (endo X h) u <= fonc (endo X h') u;
  endo_round : forall (X Y : CPO) (q : EP Y X),
    endo X (ccomp (emb q) (prj q)) = ccomp (emb (ar Y X q)) (prj (ar Y X q))
}.

(* the round trips of the images increase with those of the pairs *)
Lemma ar_round_le (G : ADM0) (X Y1 Y2 : CPO) (q1 : EP Y1 X) (q2 : EP Y2 X) :
(forall x, fonc (emb q1) (fonc (prj q1) x) <=
           fonc (emb q2) (fonc (prj q2) x)) ->
forall u : ob G X,
  fonc (emb (ar G Y1 X q1)) (fonc (prj (ar G Y1 X q1)) u) <=
  fonc (emb (ar G Y2 X q2)) (fonc (prj (ar G Y2 X q2)) u).
Proof.
intros H u.
assert (E : ar G Y1 X q1 =
  ep_comp (ob G Y1) (ob G Y2) (ob G X)
    (ar G Y1 Y2 (fac Y1 Y2 X q1 q2 H)) (ar G Y2 X q2)).
{ rewrite ar_comp. f_equal. symmetry. apply fac_comp. }
rewrite E.
change (fonc (emb (ar G Y2 X q2))
    (fonc (emb (ar G Y1 Y2 (fac Y1 Y2 X q1 q2 H)))
       (fonc (prj (ar G Y1 Y2 (fac Y1 Y2 X q1 q2 H)))
          (fonc (prj (ar G Y2 X q2)) u))) <=
  fonc (emb (ar G Y2 X q2)) (fonc (prj (ar G Y2 X q2)) u)).
apply (emb_mono _ _ (ar G Y2 X q2)). apply emb_prj.
Qed.

(* a fixed domain *)
Lemma const_lub (C : DCPO) (u : C) :
is_lub (fun y => exists n : nat,
  y = fonc (emb (ep_id C)) (fonc (prj (ep_id C)) u)) u.
Proof.
split.
- intros y (n & Hy). subst. apply refl.
- intros w Hw. apply Hw. now exists 0.
Qed.

Lemma const_endo_round (C : DCPO) :
idC C = ccomp (emb (ep_id C)) (prj (ep_id C)).
Proof.
apply CONT_equal. reflexivity.
Qed.

Definition const_adm0 (C : DCPO) : ADM0 :=
{| ob := fun _ => C;
   ar := fun _ _ _ => ep_id C;
   ar_id := fun _ => eq_refl;
   ar_comp := fun _ _ _ _ _ => ep_comp_id_l C C (ep_id C);
   ar_lub := fun _ _ _ _ _ u => const_lub C u;
   endo := fun _ _ => idC C;
   endo_id := fun _ => eq_refl;
   endo_mono := fun _ _ _ _ u => refl u;
   endo_round := fun _ _ _ => const_endo_round C |}.

(* the parameter *)
Definition par_adm0 : ADM0 :=
{| ob := fun X : CPO => X : DCPO;
   ar := fun (X Y : CPO) (p : EP X Y) => p;
   ar_id := fun _ => eq_refl;
   ar_comp := fun _ _ _ _ _ => eq_refl;
   ar_lub := fun _ _ _ _ Hlub u => Hlub u;
   endo := fun (X : CPO) (h : CONT X X) => h;
   endo_id := fun _ => eq_refl;
   endo_mono := fun _ _ _ H u => H u;
   endo_round := fun _ _ _ => eq_refl |}.

(* admissible constructions whose domains have a least element *)
Record PADM0 : Type := {
  pa0 :> ADM0;
  pab0 : forall X : CPO, ob pa0 X;
  pab_least0 : forall (X : CPO) (x : ob pa0 X), pab0 X <= x
}.

Definition pob0 (G : PADM0) (X : CPO) : CPO :=
{| dcpo_cpo := ob G X; bot := pab0 G X; bot_least := pab_least0 G X |}.

Definition par_padm0 : PADM0 :=
{| pa0 := par_adm0; pab0 := fun X : CPO => @bot X;
   pab_least0 := fun X : CPO => @bot_least X |}.

(* the pair between function spaces *)
Section FunEP.

Variables A1 B1 : DCPO.
Variables A2 B2 : CPO.
Variable p1 : EP A1 B1.
Variable p2 : EP A2 B2.

Definition fe (f : CONT A1 A2) : CONT B1 B2 :=
ccomp (emb p2) (ccomp f (prj p1)).

Definition fp (g : CONT B1 B2) : CONT A1 A2 :=
ccomp (prj p2) (ccomp g (emb p1)).

Lemma fe_continuous :
is_continuous (P1 := CONT_DCPO A1 A2) (P2 := CONT_DCPO B1 B2) fe.
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO A1 A2) (B := B1) (C := B2) fe).
apply (exp_is_continuous (P := CONT_DCPO A1 A2) (A := B1) (B := B2)).
intro b.
exact (comp_is_continuous (P1 := CONT_DCPO A1 A2) (P2 := A2) (P3 := B2)
  (fonc (emb p2)) (fun f : CONT A1 A2 => fonc f (fonc (prj p1) b))
  (cont (emb p2)) (eval_is_continuous_snd (fonc (prj p1) b))).
Qed.

Lemma fp_continuous :
is_continuous (P1 := CONT_DCPO B1 B2) (P2 := CONT_DCPO A1 A2) fp.
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO B1 B2) (B := A1) (C := A2) fp).
apply (exp_is_continuous (P := CONT_DCPO B1 B2) (A := A1) (B := A2)).
intro a.
exact (comp_is_continuous (P1 := CONT_DCPO B1 B2) (P2 := B2) (P3 := A2)
  (fonc (prj p2)) (fun g : CONT B1 B2 => fonc g (fonc (emb p1) a))
  (cont (prj p2)) (eval_is_continuous_snd (fonc (emb p1) a))).
Qed.

Definition feC : CONT (CONT_DCPO A1 A2) (CONT_DCPO B1 B2) :=
@Build_CONT (CONT_DCPO A1 A2) (CONT_DCPO B1 B2) fe fe_continuous.

Definition fpC : CONT (CONT_DCPO B1 B2) (CONT_DCPO A1 A2) :=
@Build_CONT (CONT_DCPO B1 B2) (CONT_DCPO A1 A2) fp fp_continuous.

Lemma fun_prj_emb (f : CONT_DCPO A1 A2) : fonc fpC (fonc feC f) = f.
Proof.
apply (CONT_equal (A := A1) (B := A2)). extensionality a.
change (fonc (prj p2) (fonc (emb p2)
  (fonc f (fonc (prj p1) (fonc (emb p1) a)))) = fonc f a).
now rewrite !prj_emb.
Qed.

Lemma fun_emb_prj (g : CONT_DCPO B1 B2) : fonc feC (fonc fpC g) <= g.
Proof.
intro b.
change (fonc (emb p2) (fonc (prj p2)
  (fonc g (fonc (emb p1) (fonc (prj p1) b)))) <= fonc g b).
apply (trans _ (fonc g (fonc (emb p1) (fonc (prj p1) b))));
  [apply emb_prj | ].
apply (continuous_implies_monotonic _ (cont g)). apply emb_prj.
Qed.

Definition fun_ep : EP (CONT_DCPO A1 A2) (CONT_DCPO B1 B2) :=
{| emb := feC; prj := fpC;
   prj_emb := fun_prj_emb; emb_prj := fun_emb_prj |}.

End FunEP.

(* a function between function spaces: before by g1, after by g2 *)
Section ConjMap.

Variables A1 B1 A2 B2 : DCPO.
Variable g1 : CONT B1 A1.
Variable g2 : CONT A2 B2.

Definition cm (f : CONT A1 A2) : CONT B1 B2 := ccomp g2 (ccomp f g1).

Lemma cm_continuous :
is_continuous (P1 := CONT_DCPO A1 A2) (P2 := CONT_DCPO B1 B2) cm.
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO A1 A2) (B := B1) (C := B2) cm).
apply (exp_is_continuous (P := CONT_DCPO A1 A2) (A := B1) (B := B2)).
intro b.
exact (comp_is_continuous (P1 := CONT_DCPO A1 A2) (P2 := A2) (P3 := B2)
  (fonc g2) (fun f : CONT A1 A2 => fonc f (fonc g1 b))
  (cont g2) (eval_is_continuous_snd (fonc g1 b))).
Qed.

Definition cmC : CONT (CONT_DCPO A1 A2) (CONT_DCPO B1 B2) :=
@Build_CONT (CONT_DCPO A1 A2) (CONT_DCPO B1 B2) cm cm_continuous.

End ConjMap.

(* function spaces of admissible constructions are admissible *)
Section FunAdm.

Variable G1 : ADM0.
Variable G2 : PADM0.

Definition fun_ob (X : CPO) : DCPO := CONT_DCPO (ob G1 X) (pob0 G2 X).

Definition fun_ar (X Y : CPO) (p : EP X Y) : EP (fun_ob X) (fun_ob Y) :=
fun_ep (ob G1 X) (ob G1 Y) (pob0 G2 X) (pob0 G2 Y) (ar G1 X Y p) (ar G2 X Y p).

Lemma fun_ar_id (X : CPO) : fun_ar X X (ep_id X) = ep_id (fun_ob X).
Proof.
apply EP_equal. apply CONT_equal. extensionality f.
apply (CONT_equal (A := ob G1 X) (B := ob G2 X)). extensionality z.
change (fonc (emb (ar G2 X X (ep_id X)))
    (fonc f (fonc (prj (ar G1 X X (ep_id X))) z)) = fonc f z).
rewrite (ar_id G1 X), (ar_id G2 X). reflexivity.
Qed.

Lemma fun_ar_comp (X Y Z : CPO) (p : EP X Y) (q : EP Y Z) :
ep_comp (fun_ob X) (fun_ob Y) (fun_ob Z) (fun_ar X Y p) (fun_ar Y Z q) =
fun_ar X Z (ep_comp X Y Z p q).
Proof.
apply EP_equal. apply CONT_equal. extensionality f.
apply (CONT_equal (A := ob G1 Z) (B := ob G2 Z)). extensionality z.
change (fonc (emb (ar G2 Y Z q)) (fonc (emb (ar G2 X Y p))
    (fonc f (fonc (prj (ar G1 X Y p)) (fonc (prj (ar G1 Y Z q)) z)))) =
  fonc (emb (ar G2 X Z (ep_comp X Y Z p q)))
    (fonc f (fonc (prj (ar G1 X Z (ep_comp X Y Z p q))) z))).
rewrite <- (ar_comp G1 X Y Z p q), <- (ar_comp G2 X Y Z p q).
reflexivity.
Qed.

Section Lub.

Variable X : CPO.
Variable Y : nat -> CPO.
Variable q : forall n, EP (Y n) X.

Hypothesis Hle : forall n k x, Nat.le n k ->
  fonc (emb (q n)) (fonc (prj (q n)) x) <=
  fonc (emb (q k)) (fonc (prj (q k)) x).
Hypothesis Hlub : forall x, is_lub (fun y => exists n,
  y = fonc (emb (q n)) (fonc (prj (q n)) x)) x.

Local Abbreviation r1 n z :=
  (fonc (emb (ar G1 (Y n) X (q n))) (fonc (prj (ar G1 (Y n) X (q n))) z)).
Local Abbreviation r2 n z :=
  (fonc (emb (ar G2 (Y n) X (q n))) (fonc (prj (ar G2 (Y n) X (q n))) z)).

Lemma r1_le (n k : nat) (z : ob G1 X) : Nat.le n k -> r1 n z <= r1 k z.
Proof.
intro H. apply (ar_round_le G1 X (Y n) (Y k) (q n) (q k)).
intro x. now apply Hle.
Qed.

Lemma r2_le (n k : nat) (z : ob G2 X) : Nat.le n k -> r2 n z <= r2 k z.
Proof.
intro H. apply (ar_round_le G2 X (Y n) (Y k) (q n) (q k)).
intro x. now apply Hle.
Qed.

Lemma r2_mono (n : nat) (z z' : ob G2 X) : z <= z' -> r2 n z <= r2 n z'.
Proof.
intro H. apply (emb_mono _ _ (ar G2 (Y n) X (q n))).
now apply (prj_mono _ _ (ar G2 (Y n) X (q n))).
Qed.

Lemma fun_ar_lub (u : fun_ob X) :
is_lub (fun y => exists n,
  y = fonc (emb (fun_ar (Y n) X (q n)))
        (fonc (prj (fun_ar (Y n) X (q n))) u)) u.
Proof.
split.
- intros y (n & Hy). subst y. apply (emb_prj (fun_ar (Y n) X (q n)) u).
- intros w Hw.
  change (forall x : ob G1 X, fonc u x <= fonc w x). intro x.
  apply (proj2 (ar_lub G2 X Y q Hle Hlub (fonc u x))).
  intros y (n & Hy). subst y.
  pose (gC := ccomp (emb (ar G2 (Y n) X (q n)))
    (ccomp (prj (ar G2 (Y n) X (q n))) u) : CONT (ob G1 X) (ob G2 X)).
  assert (Hd : is_directed (fun y => exists m, y = r1 m x)).
  { apply (seq_directed (fun m => r1 m x)). intros m k Hmk. now apply r1_le. }
  assert (HL := continuous_implies_commutes_with_lub (fonc gC) (cont gC)
    _ _ Hd (ar_lub G1 X Y q Hle Hlub x)).
  apply (proj2 HL).
  intros y (z & (m & Hz) & Hy). subst y z.
  change (r2 n (fonc u (r1 m x)) <= fonc w x).
  pose (k := Nat.max n m).
  apply (trans _ (r2 k (fonc u (r1 k x)))).
  + apply (trans _ (r2 k (fonc u (r1 m x)))).
    * apply r2_le. apply Nat.le_max_l.
    * apply r2_mono. apply (continuous_implies_monotonic _ (cont u)).
      apply r1_le. apply Nat.le_max_r.
  + assert (Hk := Hw (fonc (emb (fun_ar (Y k) X (q k)))
      (fonc (prj (fun_ar (Y k) X (q k))) u)) (ex_intro _ k eq_refl)).
    exact (Hk x).
Qed.

End Lub.

(* the action on endofunctions: f to (G2 h) o f o (G1 h) *)
Definition fun_endo (X : CPO) (h : CONT X X) : CONT (fun_ob X) (fun_ob X) :=
cmC (ob G1 X) (ob G1 X) (pob0 G2 X) (pob0 G2 X) (endo G1 X h) (endo G2 X h).

Lemma fun_endo_id (X : CPO) : fun_endo X (idC X) = idC (fun_ob X).
Proof.
apply CONT_equal. extensionality f.
apply (CONT_equal (A := ob G1 X) (B := ob G2 X)). extensionality z.
change (fonc (endo G2 X (idC X)) (fonc f (fonc (endo G1 X (idC X)) z)) =
  fonc f z).
rewrite (endo_id G1 X), (endo_id G2 X). reflexivity.
Qed.

Lemma fun_endo_mono (X : CPO) (h h' : CONT X X) :
(forall x, fonc h x <= fonc h' x) ->
forall u, fonc (fun_endo X h) u <= fonc (fun_endo X h') u.
Proof.
intros H f z.
change (fonc (endo G2 X h) (fonc f (fonc (endo G1 X h) z)) <=
  fonc (endo G2 X h') (fonc f (fonc (endo G1 X h') z))).
apply (trans _ (fonc (endo G2 X h') (fonc f (fonc (endo G1 X h) z)))).
- exact (endo_mono G2 X h h' H _).
- apply (continuous_implies_monotonic _ (cont (endo G2 X h'))).
  apply (continuous_implies_monotonic _ (cont f)).
  exact (endo_mono G1 X h h' H z).
Qed.

Lemma fun_endo_round (X Y : CPO) (q : EP Y X) :
fun_endo X (ccomp (emb q) (prj q)) =
ccomp (emb (fun_ar Y X q)) (prj (fun_ar Y X q)).
Proof.
unfold fun_endo. rewrite (endo_round G1 X Y q), (endo_round G2 X Y q).
apply CONT_equal. extensionality f.
apply (CONT_equal (A := ob G1 X) (B := ob G2 X)). reflexivity.
Qed.

Definition fun_adm0 : ADM0 :=
{| ob := fun_ob; ar := fun_ar; ar_id := fun_ar_id; ar_comp := fun_ar_comp;
   ar_lub := fun_ar_lub; endo := fun_endo; endo_id := fun_endo_id;
   endo_mono := fun_endo_mono; endo_round := fun_endo_round |}.

Definition fun_padm0 : PADM0 :=
{| pa0 := fun_adm0;
   pab0 := fun X : CPO => @bot (CONT_CPO (ob G1 X) (pob0 G2 X));
   pab_least0 := fun X : CPO => @bot_least (CONT_CPO (ob G1 X) (pob0 G2 X)) |}.

End FunAdm.
