(* Constructions on families of CPOs, for systems of domain equations. *)
From Stdlib Require Import FunctionalExtensionality ProofIrrelevance Arith.
From HO Require Export AdmProd.

Unset Implicit Arguments.

Lemma idC_comp (C : DCPO) : idC C = ccomp (idC C) (idC C).
Proof. now apply CONT_equal. Qed.

(* a pair of continuous functions, on products *)
Section PMap.

Variables A1 B1 A2 B2 : DCPO.
Variable f1 : CONT A1 B1.
Variable f2 : CONT A2 B2.

Definition pmap_fun (z : A1 * A2) : B1 * B2 :=
(fonc f1 (fst z), fonc f2 (snd z)).

Lemma pmap_continuous :
is_continuous (P1 := PROD_DCPO A1 A2) (P2 := PROD_DCPO B1 B2) pmap_fun.
Proof.
apply (pairing_is_continuous (PROD_DCPO A1 A2) B1 B2).
- exact (comp_is_continuous (P1 := PROD_DCPO A1 A2) (P2 := A1) (P3 := B1)
    (fonc f1) fst (cont f1) (fst_is_continuous A1 A2)).
- exact (comp_is_continuous (P1 := PROD_DCPO A1 A2) (P2 := A2) (P3 := B2)
    (fonc f2) snd (cont f2) (snd_is_continuous A1 A2)).
Qed.

Definition pmapC : CONT (PROD_DCPO A1 A2) (PROD_DCPO B1 B2) :=
@Build_CONT (PROD_DCPO A1 A2) (PROD_DCPO B1 B2) pmap_fun pmap_continuous.

End PMap.

(* composition before and after, on function spaces *)
Section FMap.

Variables A1 B1 : DCPO.
Variables A2 B2 : CPO.
Variable c1 : CONT B1 A1.
Variable c2 : CONT A2 B2.

Definition fm (f : CONT A1 A2) : CONT B1 B2 := ccomp c2 (ccomp f c1).

Lemma fm_continuous :
is_continuous (P1 := CONT_DCPO A1 A2) (P2 := CONT_DCPO B1 B2) fm.
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO A1 A2) (B := B1) (C := B2) fm).
apply (exp_is_continuous (P := CONT_DCPO A1 A2) (A := B1) (B := B2)).
intro b.
exact (comp_is_continuous (P1 := CONT_DCPO A1 A2) (P2 := A2) (P3 := B2)
  (fonc c2) (fun f : CONT A1 A2 => fonc f (fonc c1 b))
  (cont c2) (eval_is_continuous_snd (fonc c1 b))).
Qed.

Definition fmapC : CONT (CONT_DCPO A1 A2) (CONT_DCPO B1 B2) :=
@Build_CONT (CONT_DCPO A1 A2) (CONT_DCPO B1 B2) fm fm_continuous.

End FMap.

Section Sys.

(* the indices of the unknowns *)
Variable I : Type.

(* pairs between two families of CPOs *)
Definition FEP (X Y : I -> CPO) : Type := forall i, EP (X i) (Y i).

Definition fep_id (X : I -> CPO) : FEP X X := fun i => ep_id (X i).

Definition fep_comp (X Y Z : I -> CPO) (p : FEP X Y) (q : FEP Y Z) : FEP X Z :=
fun i => ep_comp (X i) (Y i) (Z i) (p i) (q i).

(* a continuous function on every member of a family *)
Definition FEND (X : I -> CPO) : Type := forall i, CONT (X i) (X i).

Definition fend_id (X : I -> CPO) : FEND X := fun i => idC (X i).

(* the round trips of a family of pairs *)
Definition fround (X Y : I -> CPO) (q : FEP Y X) : FEND X :=
fun i => ccomp (emb (q i)) (prj (q i)).

(* the round trips of a sequence of families of pairs increase *)
Definition incr (X : I -> CPO) (Y : nat -> I -> CPO)
(q : forall n, FEP (Y n) X) : Prop :=
forall i n k (x : X i), Nat.le n k ->
  fonc (emb (q n i)) (fonc (prj (q n i)) x) <=
  fonc (emb (q k i)) (fonc (prj (q k i)) x).

(* every element is the lub of its round trips *)
Definition tends (X : I -> CPO) (Y : nat -> I -> CPO)
(q : forall n, FEP (Y n) X) : Prop :=
forall i (x : X i), is_lub (fun y => exists n,
  y = fonc (emb (q n i)) (fonc (prj (q n i)) x)) x.

(* constructions on families to which the general theorem applies *)
Record SADM0 : Type := {
  sob : (I -> CPO) -> DCPO;
  sar : forall X Y : I -> CPO, FEP X Y -> EP (sob X) (sob Y);
  sar_id : forall X : I -> CPO, sar X X (fep_id X) = ep_id (sob X);
  sar_comp : forall (X Y Z : I -> CPO) (p : FEP X Y) (q : FEP Y Z),
    ep_comp (sob X) (sob Y) (sob Z) (sar X Y p) (sar Y Z q) =
    sar X Z (fep_comp X Y Z p q);
  sar_lub : forall (X : I -> CPO) (Y : nat -> I -> CPO)
    (q : forall n, FEP (Y n) X), incr X Y q -> tends X Y q ->
    forall u : sob X, is_lub (fun y => exists n,
      y = fonc (emb (sar (Y n) X (q n)))
            (fonc (prj (sar (Y n) X (q n))) u)) u;
  sact : forall X : I -> CPO, FEND X -> CONT (sob X) (sob X);
  sact_mono : forall (X : I -> CPO) (h h' : FEND X),
    (forall i x, fonc (h i) x <= fonc (h' i) x) ->
    forall u, fonc (sact X h) u <= fonc (sact X h') u;
  sact_round : forall (X Y : I -> CPO) (q : FEP Y X),
    sact X (fround X Y q) = ccomp (emb (sar Y X q)) (prj (sar Y X q))
}.

(* the action on the identities is the identity *)
Lemma sact_id (G : SADM0) (X : I -> CPO) :
sact G X (fend_id X) = idC (sob G X).
Proof.
assert (E : fend_id X = fround X X (fep_id X)).
{ extensionality i. now apply CONT_equal. }
rewrite E, sact_round, sar_id. now apply CONT_equal.
Qed.

(* the round trips of the images increase with those of the pairs *)
Lemma sar_round_le (G : SADM0) (X Y1 Y2 : I -> CPO)
(q1 : FEP Y1 X) (q2 : FEP Y2 X) :
(forall i x, fonc (emb (q1 i)) (fonc (prj (q1 i)) x) <=
             fonc (emb (q2 i)) (fonc (prj (q2 i)) x)) ->
forall u : sob G X,
  fonc (emb (sar G Y1 X q1)) (fonc (prj (sar G Y1 X q1)) u) <=
  fonc (emb (sar G Y2 X q2)) (fonc (prj (sar G Y2 X q2)) u).
Proof.
intros H u.
pose (f := (fun i => fac (Y1 i) (Y2 i) (X i) (q1 i) (q2 i) (H i)) : FEP Y1 Y2).
assert (E : sar G Y1 X q1 =
  ep_comp (sob G Y1) (sob G Y2) (sob G X) (sar G Y1 Y2 f) (sar G Y2 X q2)).
{ rewrite sar_comp. f_equal. extensionality i. symmetry.
  exact (fac_comp (Y1 i) (Y2 i) (X i) (q1 i) (q2 i) (H i)). }
rewrite E.
change (fonc (emb (sar G Y2 X q2))
    (fonc (emb (sar G Y1 Y2 f))
       (fonc (prj (sar G Y1 Y2 f)) (fonc (prj (sar G Y2 X q2)) u))) <=
  fonc (emb (sar G Y2 X q2)) (fonc (prj (sar G Y2 X q2)) u)).
apply (emb_mono _ _ (sar G Y2 X q2)). apply emb_prj.
Qed.

(* a fixed domain *)
Definition sconst0 (C : DCPO) : SADM0 :=
{| sob := fun _ => C;
   sar := fun _ _ _ => ep_id C;
   sar_id := fun _ => eq_refl;
   sar_comp := fun _ _ _ _ _ => ep_comp_id_l C C (ep_id C);
   sar_lub := fun _ _ _ _ _ u => const_lub C u;
   sact := fun _ _ => idC C;
   sact_mono := fun _ _ _ _ u => refl u;
   sact_round := fun _ _ _ => idC_comp C |}.

(* the unknown of index j *)
Definition sproj0 (j : I) : SADM0 :=
{| sob := fun X : I -> CPO => X j : DCPO;
   sar := fun (X Y : I -> CPO) (p : FEP X Y) => p j;
   sar_id := fun _ => eq_refl;
   sar_comp := fun _ _ _ _ _ => eq_refl;
   sar_lub := fun _ _ _ _ Hlub u => Hlub j u;
   sact := fun (X : I -> CPO) (h : FEND X) => h j;
   sact_mono := fun _ _ _ H u => H j u;
   sact_round := fun _ _ _ => eq_refl |}.

(* constructions whose domains have a least element *)
Record PSADM0 : Type := {
  spa0 :> SADM0;
  spab0 : forall X : I -> CPO, sob spa0 X;
  spab_least0 : forall (X : I -> CPO) (x : sob spa0 X), spab0 X <= x
}.

Definition spob0 (G : PSADM0) (X : I -> CPO) : CPO :=
{| dcpo_cpo := sob G X; bot := spab0 G X; bot_least := spab_least0 G X |}.

Definition sproj_p0 (j : I) : PSADM0 :=
{| spa0 := sproj0 j; spab0 := fun X : I -> CPO => @bot (X j);
   spab_least0 := fun X : I -> CPO => @bot_least (X j) |}.

(* products *)
Section SProd.

Variables G1 G2 : SADM0.

Definition sprod_ob (X : I -> CPO) : DCPO :=
PROD_DCPO (sob G1 X) (sob G2 X).

Definition sprod_ar (X Y : I -> CPO) (p : FEP X Y) :
EP (sprod_ob X) (sprod_ob Y) :=
prod_ep (sob G1 X) (sob G1 Y) (sob G2 X) (sob G2 Y)
  (sar G1 X Y p) (sar G2 X Y p).

Lemma sprod_ar_id (X : I -> CPO) :
sprod_ar X X (fep_id X) = ep_id (sprod_ob X).
Proof.
unfold sprod_ar. rewrite (sar_id G1 X), (sar_id G2 X).
apply EP_equal. apply CONT_equal. extensionality z. now destruct z.
Qed.

Lemma sprod_ar_comp (X Y Z : I -> CPO) (p : FEP X Y) (q : FEP Y Z) :
ep_comp (sprod_ob X) (sprod_ob Y) (sprod_ob Z)
  (sprod_ar X Y p) (sprod_ar Y Z q) =
sprod_ar X Z (fep_comp X Y Z p q).
Proof.
unfold sprod_ar.
rewrite <- (sar_comp G1 X Y Z p q), <- (sar_comp G2 X Y Z p q).
apply EP_equal. apply CONT_equal. extensionality z. now destruct z.
Qed.

Lemma sprod_ar_lub (X : I -> CPO) (Y : nat -> I -> CPO)
(q : forall n, FEP (Y n) X) : incr X Y q -> tends X Y q ->
forall u : sprod_ob X, is_lub (fun y => exists n,
   y = fonc (emb (sprod_ar (Y n) X (q n)))
         (fonc (prj (sprod_ar (Y n) X (q n))) u)) u.
Proof.
intros Hle Hlub u. split.
- intros y (n & Hy). subst y. apply (emb_prj (sprod_ar (Y n) X (q n)) u).
- intros w Hw. destruct u as (u1 & u2), w as (w1 & w2). split.
  + apply (proj2 (sar_lub G1 X Y q Hle Hlub u1)).
    intros y (n & Hy). subst y.
    exact (proj1 (Hw _ (ex_intro _ n eq_refl))).
  + apply (proj2 (sar_lub G2 X Y q Hle Hlub u2)).
    intros y (n & Hy). subst y.
    exact (proj2 (Hw _ (ex_intro _ n eq_refl))).
Qed.

Definition sprod_act (X : I -> CPO) (h : FEND X) :
CONT (sprod_ob X) (sprod_ob X) :=
pmapC (sob G1 X) (sob G1 X) (sob G2 X) (sob G2 X)
  (sact G1 X h) (sact G2 X h).

Lemma sprod_act_mono (X : I -> CPO) (h h' : FEND X) :
(forall i x, fonc (h i) x <= fonc (h' i) x) ->
forall u, fonc (sprod_act X h) u <= fonc (sprod_act X h') u.
Proof.
intros H (u1 & u2). split; apply sact_mono; exact H.
Qed.

Lemma sprod_act_round (X Y : I -> CPO) (q : FEP Y X) :
sprod_act X (fround X Y q) =
ccomp (emb (sprod_ar Y X q)) (prj (sprod_ar Y X q)).
Proof.
unfold sprod_act. rewrite !sact_round.
apply CONT_equal. extensionality z. now destruct z.
Qed.

Definition sprod0 : SADM0 :=
{| sob := sprod_ob; sar := sprod_ar; sar_id := sprod_ar_id;
   sar_comp := sprod_ar_comp; sar_lub := sprod_ar_lub;
   sact := sprod_act; sact_mono := sprod_act_mono;
   sact_round := sprod_act_round |}.

End SProd.

(* lifts *)
Section SLift.

Variable G : SADM0.

Definition slift_ob (X : I -> CPO) : DCPO := LIFT_DCPO (sob G X).

Definition slift_ar (X Y : I -> CPO) (p : FEP X Y) :
EP (slift_ob X) (slift_ob Y) :=
lift_ep (sob G X) (sob G Y) (sar G X Y p).

Lemma slift_ar_id (X : I -> CPO) :
slift_ar X X (fep_id X) = ep_id (slift_ob X).
Proof.
unfold slift_ar. rewrite (sar_id G X).
apply EP_equal. apply CONT_equal. extensionality o. now destruct o.
Qed.

Lemma slift_ar_comp (X Y Z : I -> CPO) (p : FEP X Y) (q : FEP Y Z) :
ep_comp (slift_ob X) (slift_ob Y) (slift_ob Z)
  (slift_ar X Y p) (slift_ar Y Z q) =
slift_ar X Z (fep_comp X Y Z p q).
Proof.
unfold slift_ar. rewrite <- (sar_comp G X Y Z p q).
apply EP_equal. apply CONT_equal. extensionality o. now destruct o.
Qed.

Lemma slift_ar_lub (X : I -> CPO) (Y : nat -> I -> CPO)
(q : forall n, FEP (Y n) X) : incr X Y q -> tends X Y q ->
forall u : slift_ob X, is_lub (fun y => exists n,
   y = fonc (emb (slift_ar (Y n) X (q n)))
         (fonc (prj (slift_ar (Y n) X (q n))) u)) u.
Proof.
intros Hle Hlub u. split.
- intros y (n & Hy). subst y. apply (emb_prj (slift_ar (Y n) X (q n)) u).
- intros w Hw. destruct u as [v|];
    [ | apply (bot_least (c := LIFT_CPO (sob G X)))].
  destruct (lift_le_inv (sob G X) _ w (Hw _ (ex_intro _ 0 eq_refl)))
    as (w' & Hw' & _). subst w.
  apply (lift_le_lift (sob G X)).
  apply (proj2 (sar_lub G X Y q Hle Hlub v)).
  intros y (n & Hy). subst y.
  apply (lift_le_lift (sob G X)).
  exact (Hw _ (ex_intro _ n eq_refl)).
Qed.

Definition slift_act (X : I -> CPO) (h : FEND X) :
CONT (slift_ob X) (slift_ob X) :=
lmap (sob G X) (sob G X) (sact G X h).

Lemma slift_act_mono (X : I -> CPO) (h h' : FEND X) :
(forall i x, fonc (h i) x <= fonc (h' i) x) ->
forall u, fonc (slift_act X h) u <= fonc (slift_act X h') u.
Proof.
intros H [v|]; [ | apply refl].
apply (lift_le_lift (sob G X)). apply sact_mono. exact H.
Qed.

Lemma slift_act_round (X Y : I -> CPO) (q : FEP Y X) :
slift_act X (fround X Y q) =
ccomp (emb (slift_ar Y X q)) (prj (slift_ar Y X q)).
Proof.
unfold slift_act. rewrite sact_round.
apply CONT_equal. extensionality o. now destruct o.
Qed.

Definition slift0 : SADM0 :=
{| sob := slift_ob; sar := slift_ar; sar_id := slift_ar_id;
   sar_comp := slift_ar_comp; sar_lub := slift_ar_lub;
   sact := slift_act; sact_mono := slift_act_mono;
   sact_round := slift_act_round |}.

Definition slift_p0 : PSADM0 :=
{| spa0 := slift0; spab0 := fun X : I -> CPO => lbot;
   spab_least0 := fun (X : I -> CPO) (x : slift_ob X) =>
     bot_least (c := LIFT_CPO (sob G X)) x |}.

End SLift.

(* sums of families *)
Section SFam.

Variable A : Type.
Variable G : A -> SADM0.

Definition sfam_ob (X : I -> CPO) : DCPO :=
SG_DCPO A (fun a => sob (G a) X).

Definition sfam_ar (X Y : I -> CPO) (p : FEP X Y) :
EP (sfam_ob X) (sfam_ob Y) :=
fam_ep A (fun a => sob (G a) X) (fun a => sob (G a) Y)
  (fun a => sar (G a) X Y p).

Lemma sfam_ar_id (X : I -> CPO) :
sfam_ar X X (fep_id X) = ep_id (sfam_ob X).
Proof.
apply EP_equal. apply CONT_equal. extensionality z. destruct z as (a & x).
change (sg A (fun a => sob (G a) X) a
    (fonc (emb (sar (G a) X X (fep_id X))) x) =
  sg A (fun a => sob (G a) X) a x).
now rewrite (sar_id (G a) X).
Qed.

Lemma sfam_ar_comp (X Y Z : I -> CPO) (p : FEP X Y) (q : FEP Y Z) :
ep_comp (sfam_ob X) (sfam_ob Y) (sfam_ob Z)
  (sfam_ar X Y p) (sfam_ar Y Z q) =
sfam_ar X Z (fep_comp X Y Z p q).
Proof.
apply EP_equal. apply CONT_equal. extensionality z. destruct z as (a & x).
change (sg A (fun a => sob (G a) Z) a
    (fonc (emb (sar (G a) Y Z q)) (fonc (emb (sar (G a) X Y p)) x)) =
  sg A (fun a => sob (G a) Z) a
    (fonc (emb (sar (G a) X Z (fep_comp X Y Z p q))) x)).
now rewrite <- (sar_comp (G a) X Y Z p q).
Qed.

Lemma sfam_ar_lub (X : I -> CPO) (Y : nat -> I -> CPO)
(q : forall n, FEP (Y n) X) : incr X Y q -> tends X Y q ->
forall u : sfam_ob X, is_lub (fun y => exists n,
   y = fonc (emb (sfam_ar (Y n) X (q n)))
         (fonc (prj (sfam_ar (Y n) X (q n))) u)) u.
Proof.
intros Hle Hlub u. split.
- intros y (n & Hy). subst y. apply (emb_prj (sfam_ar (Y n) X (q n)) u).
- intros w Hw. destruct u as (a & v).
  destruct (sg_le_inv_l A (fun a => sob (G a) X) a _ w
    (Hw _ (ex_intro _ 0 eq_refl))) as (w' & Hw' & _). subst w.
  apply (sg_le_same A (fun a => sob (G a) X) a).
  apply (proj2 (sar_lub (G a) X Y q Hle Hlub v)).
  intros y (n & Hy). subst y.
  apply (sg_le_same A (fun a => sob (G a) X) a).
  exact (Hw _ (ex_intro _ n eq_refl)).
Qed.

Definition sfam_act (X : I -> CPO) (h : FEND X) :
CONT (sfam_ob X) (sfam_ob X) :=
sgmap A (fun a => sob (G a) X) (fun a => sob (G a) X)
  (fun a => sact (G a) X h).

Lemma sfam_act_mono (X : I -> CPO) (h h' : FEND X) :
(forall i x, fonc (h i) x <= fonc (h' i) x) ->
forall u, fonc (sfam_act X h) u <= fonc (sfam_act X h') u.
Proof.
intros H (a & v).
apply (sg_le_same A (fun a => sob (G a) X) a). apply sact_mono. exact H.
Qed.

Lemma sfam_act_round (X Y : I -> CPO) (q : FEP Y X) :
sfam_act X (fround X Y q) =
ccomp (emb (sfam_ar Y X q)) (prj (sfam_ar Y X q)).
Proof.
apply CONT_equal. extensionality z. destruct z as (a & v).
change (sg A (fun a => sob (G a) X) a
    (fonc (sact (G a) X (fround X Y q)) v) =
  sg A (fun a => sob (G a) X) a
    (fonc (ccomp (emb (sar (G a) Y X q)) (prj (sar (G a) Y X q))) v)).
now rewrite sact_round.
Qed.

Definition sfam0 : SADM0 :=
{| sob := sfam_ob; sar := sfam_ar; sar_id := sfam_ar_id;
   sar_comp := sfam_ar_comp; sar_lub := sfam_ar_lub;
   sact := sfam_act; sact_mono := sfam_act_mono;
   sact_round := sfam_act_round |}.

End SFam.

(* function spaces *)
Section SFun.

Variable G1 : SADM0.
Variable G2 : PSADM0.

Definition sfun_ob (X : I -> CPO) : DCPO :=
CONT_DCPO (sob G1 X) (spob0 G2 X).

Definition sfun_ar (X Y : I -> CPO) (p : FEP X Y) :
EP (sfun_ob X) (sfun_ob Y) :=
fun_ep (sob G1 X) (sob G1 Y) (spob0 G2 X) (spob0 G2 Y)
  (sar G1 X Y p) (sar G2 X Y p).

Lemma sfun_ar_id (X : I -> CPO) :
sfun_ar X X (fep_id X) = ep_id (sfun_ob X).
Proof.
apply EP_equal. apply CONT_equal. extensionality f.
apply (CONT_equal (A := sob G1 X) (B := sob G2 X)). extensionality z.
change (fonc (emb (sar G2 X X (fep_id X)))
    (fonc f (fonc (prj (sar G1 X X (fep_id X))) z)) = fonc f z).
rewrite (sar_id G1 X), (sar_id G2 X). reflexivity.
Qed.

Lemma sfun_ar_comp (X Y Z : I -> CPO) (p : FEP X Y) (q : FEP Y Z) :
ep_comp (sfun_ob X) (sfun_ob Y) (sfun_ob Z)
  (sfun_ar X Y p) (sfun_ar Y Z q) =
sfun_ar X Z (fep_comp X Y Z p q).
Proof.
apply EP_equal. apply CONT_equal. extensionality f.
apply (CONT_equal (A := sob G1 Z) (B := sob G2 Z)). extensionality z.
change (fonc (emb (sar G2 Y Z q)) (fonc (emb (sar G2 X Y p))
    (fonc f (fonc (prj (sar G1 X Y p)) (fonc (prj (sar G1 Y Z q)) z)))) =
  fonc (emb (sar G2 X Z (fep_comp X Y Z p q)))
    (fonc f (fonc (prj (sar G1 X Z (fep_comp X Y Z p q))) z))).
rewrite <- (sar_comp G1 X Y Z p q), <- (sar_comp G2 X Y Z p q).
reflexivity.
Qed.

Section Lub.

Variable X : I -> CPO.
Variable Y : nat -> I -> CPO.
Variable q : forall n, FEP (Y n) X.

Hypothesis Hle : incr X Y q.
Hypothesis Hlub : tends X Y q.

Local Abbreviation r1 n z :=
  (fonc (emb (sar G1 (Y n) X (q n))) (fonc (prj (sar G1 (Y n) X (q n))) z)).
Local Abbreviation r2 n z :=
  (fonc (emb (sar G2 (Y n) X (q n))) (fonc (prj (sar G2 (Y n) X (q n))) z)).

Lemma sr1_le (n k : nat) (z : sob G1 X) : Nat.le n k -> r1 n z <= r1 k z.
Proof.
intro H. apply (sar_round_le G1 X (Y n) (Y k) (q n) (q k)).
intros i x. now apply Hle.
Qed.

Lemma sr2_le (n k : nat) (z : sob G2 X) : Nat.le n k -> r2 n z <= r2 k z.
Proof.
intro H. apply (sar_round_le G2 X (Y n) (Y k) (q n) (q k)).
intros i x. now apply Hle.
Qed.

Lemma sr2_mono (n : nat) (z z' : sob G2 X) : z <= z' -> r2 n z <= r2 n z'.
Proof.
intro H. apply (emb_mono _ _ (sar G2 (Y n) X (q n))).
now apply (prj_mono _ _ (sar G2 (Y n) X (q n))).
Qed.

Lemma sfun_ar_lub0 (u : sfun_ob X) :
is_lub (fun y => exists n,
  y = fonc (emb (sfun_ar (Y n) X (q n)))
        (fonc (prj (sfun_ar (Y n) X (q n))) u)) u.
Proof.
split.
- intros y (n & Hy). subst y. apply (emb_prj (sfun_ar (Y n) X (q n)) u).
- intros w Hw.
  change (forall x : sob G1 X, fonc u x <= fonc w x). intro x.
  apply (proj2 (sar_lub G2 X Y q Hle Hlub (fonc u x))).
  intros y (n & Hy). subst y.
  pose (gC := ccomp (emb (sar G2 (Y n) X (q n)))
    (ccomp (prj (sar G2 (Y n) X (q n))) u) : CONT (sob G1 X) (sob G2 X)).
  assert (Hd : is_directed (fun y => exists m, y = r1 m x)).
  { apply (seq_directed (fun m => r1 m x)). intros m k Hmk. now apply sr1_le. }
  assert (HL := continuous_implies_commutes_with_lub (fonc gC) (cont gC)
    _ _ Hd (sar_lub G1 X Y q Hle Hlub x)).
  apply (proj2 HL).
  intros y (z & (m & Hz) & Hy). subst y z.
  change (r2 n (fonc u (r1 m x)) <= fonc w x).
  pose (k := Nat.max n m).
  apply (trans _ (r2 k (fonc u (r1 k x)))).
  + apply (trans _ (r2 k (fonc u (r1 m x)))).
    * apply sr2_le. apply Nat.le_max_l.
    * apply sr2_mono. apply (continuous_implies_monotonic _ (cont u)).
      apply sr1_le. apply Nat.le_max_r.
  + assert (Hk := Hw (fonc (emb (sfun_ar (Y k) X (q k)))
      (fonc (prj (sfun_ar (Y k) X (q k))) u)) (ex_intro _ k eq_refl)).
    exact (Hk x).
Qed.

End Lub.

Definition sfun_ar_lub (X : I -> CPO) (Y : nat -> I -> CPO)
(q : forall n, FEP (Y n) X) (Hle : incr X Y q) (Hlub : tends X Y q) :=
sfun_ar_lub0 X Y q Hle Hlub.

Definition sfun_act (X : I -> CPO) (h : FEND X) :
CONT (sfun_ob X) (sfun_ob X) :=
fmapC (sob G1 X) (sob G1 X) (spob0 G2 X) (spob0 G2 X)
  (sact G1 X h) (sact G2 X h).

Lemma sfun_act_mono (X : I -> CPO) (h h' : FEND X) :
(forall i x, fonc (h i) x <= fonc (h' i) x) ->
forall u, fonc (sfun_act X h) u <= fonc (sfun_act X h') u.
Proof.
intros H u x.
change (fonc (sact G2 X h) (fonc u (fonc (sact G1 X h) x)) <=
  fonc (sact G2 X h') (fonc u (fonc (sact G1 X h') x))).
apply (trans _ (fonc (sact G2 X h') (fonc u (fonc (sact G1 X h) x)))).
- apply sact_mono. exact H.
- apply (continuous_implies_monotonic _ (cont (sact G2 X h'))).
  apply (continuous_implies_monotonic _ (cont u)).
  apply sact_mono. exact H.
Qed.

Lemma sfun_act_round (X Y : I -> CPO) (q : FEP Y X) :
sfun_act X (fround X Y q) =
ccomp (emb (sfun_ar Y X q)) (prj (sfun_ar Y X q)).
Proof.
unfold sfun_act. rewrite !sact_round.
apply CONT_equal. extensionality f.
apply (CONT_equal (A := sob G1 X) (B := sob G2 X)). extensionality z.
reflexivity.
Qed.

Definition sfun0 : SADM0 :=
{| sob := sfun_ob; sar := sfun_ar; sar_id := sfun_ar_id;
   sar_comp := sfun_ar_comp; sar_lub := sfun_ar_lub;
   sact := sfun_act; sact_mono := sfun_act_mono;
   sact_round := sfun_act_round |}.

Definition sfun_p0 : PSADM0 :=
{| spa0 := sfun0;
   spab0 := fun X : I -> CPO => @bot (CONT_CPO (sob G1 X) (spob0 G2 X));
   spab_least0 := fun X : I -> CPO =>
     @bot_least (CONT_CPO (sob G1 X) (spob0 G2 X)) |}.

End SFun.

(* a construction on one CPO, applied to the unknown of index j *)
Section SAt.

Variable j : I.
Variable G : ADM0.

Definition sat_ob (X : I -> CPO) : DCPO := ob G (X j).

Definition sat_ar (X Y : I -> CPO) (p : FEP X Y) : EP (sat_ob X) (sat_ob Y) :=
ar G (X j) (Y j) (p j).

Lemma sat_ar_lub (X : I -> CPO) (Y : nat -> I -> CPO)
(q : forall n, FEP (Y n) X) : incr X Y q -> tends X Y q ->
forall u : sat_ob X, is_lub (fun y => exists n,
   y = fonc (emb (sat_ar (Y n) X (q n)))
         (fonc (prj (sat_ar (Y n) X (q n))) u)) u.
Proof.
intros Hle Hlub u.
exact (ar_lub G (X j) (fun n => Y n j) (fun n => q n j)
  (fun n k x H => Hle j n k x H) (Hlub j) u).
Qed.

Definition sat0 : SADM0 :=
{| sob := sat_ob; sar := sat_ar;
   sar_id := fun X => ar_id G (X j);
   sar_comp := fun X Y Z p q => ar_comp G (X j) (Y j) (Z j) (p j) (q j);
   sar_lub := sat_ar_lub;
   sact := fun X h => endo G (X j) (h j);
   sact_mono := fun X h h' H u => endo_mono G (X j) (h j) (h' j) (H j) u;
   sact_round := fun X Y q => endo_round G (X j) (Y j) (q j) |}.

End SAt.

End Sys.
