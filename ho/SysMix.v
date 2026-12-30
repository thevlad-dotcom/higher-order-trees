(* One action on two families of functions in opposite directions. *)
From Stdlib Require Import FunctionalExtensionality IndefiniteDescription.
From HO Require Export SysFunctor LimColim.

Unset Implicit Arguments.

Ltac mx := apply CONT_equal; let z := fresh in extensionality z;
  try destruct z; reflexivity.
Ltac mxf := apply CONT_equal; let k := fresh in extensionality k;
  apply CONT_equal; let z := fresh in extensionality z; reflexivity.

(* the action for the functors of one unknown *)
Record AMIX (G : ADM0) : Type := {
  amix : forall X Y : CPO, CONT X Y -> CONT Y X -> CONT (ob G X) (ob G Y);
  amix_emb : forall (X Y : CPO) (p : EP X Y),
    emb (ar G X Y p) = amix X Y (emb p) (prj p);
  amix_prj : forall (X Y : CPO) (p : EP X Y),
    prj (ar G X Y p) = amix Y X (prj p) (emb p);
  amix_endo : forall (X : CPO) (h : CONT X X), endo G X h = amix X X h h;
  amix_id : forall X : CPO, amix X X (idC X) (idC X) = idC (ob G X);
  amix_comp : forall (X Y Z : CPO) (f : CONT X Y) (f' : CONT Y Z)
    (g : CONT Y X) (g' : CONT Z Y),
    amix X Z (ccomp f' f) (ccomp g g') =
    ccomp (amix Y Z f' g') (amix X Y f g)
}.

Definition amix_const (C : DCPO) : AMIX (const_adm0 C).
Proof.
refine (@Build_AMIX (const_adm0 C)
  (fun _ _ _ _ => idC C) _ _ _ _ _); intros; try reflexivity; mx.
Defined.

Definition amix_par : AMIX par_adm0.
Proof.
refine (@Build_AMIX par_adm0
  (fun (X Y : CPO) (f : CONT X Y) (_ : CONT Y X) => f) _ _ _ _ _);
  intros; try reflexivity; mx.
Defined.

Definition amix_prod (G1 G2 : ADM0) (M1 : AMIX G1) (M2 : AMIX G2) :
AMIX (prod_adm0 G1 G2).
Proof.
refine (@Build_AMIX (prod_adm0 G1 G2)
  (fun X Y f g =>
  pmapC (ob G1 X) (ob G1 Y) (ob G2 X) (ob G2 Y)
    (amix G1 M1 X Y f g) (amix G2 M2 X Y f g)) _ _ _ _ _).
- intros X Y p. rewrite <- (amix_emb G1 M1), <- (amix_emb G2 M2). mx.
- intros X Y p. rewrite <- (amix_prj G1 M1), <- (amix_prj G2 M2). mx.
- intros X h. rewrite <- (amix_endo G1 M1), <- (amix_endo G2 M2). mx.
- intro X. rewrite (amix_id G1 M1), (amix_id G2 M2). mx.
- intros X Y Z f f' g g'.
  rewrite (amix_comp G1 M1), (amix_comp G2 M2). mx.
Defined.

Definition amix_lift (G : ADM0) (M : AMIX G) : AMIX (lift_adm0 G).
Proof.
refine (@Build_AMIX (lift_adm0 G)
  (fun X Y f g => lmap (ob G X) (ob G Y) (amix G M X Y f g)) _ _ _ _ _).
- intros X Y p. rewrite <- (amix_emb G M). mx.
- intros X Y p. rewrite <- (amix_prj G M). mx.
- intros X h. rewrite <- (amix_endo G M). mx.
- intro X. rewrite (amix_id G M). mx.
- intros X Y Z f f' g g'. rewrite (amix_comp G M). mx.
Defined.

Definition amix_fam (A : Type) (G : A -> ADM0) (M : forall a, AMIX (G a)) :
AMIX (fam_adm0 A G).
Proof.
refine (@Build_AMIX (fam_adm0 A G)
  (fun X Y f g =>
  sgmap A (fun a => ob (G a) X) (fun a => ob (G a) Y)
    (fun a => amix (G a) (M a) X Y f g)) _ _ _ _ _).
- intros X Y p. apply CONT_equal. extensionality z. destruct z as (a & x).
  change (sg A (fun a => ob (G a) Y) a (fonc (emb (ar (G a) X Y p)) x) =
    sg A (fun a => ob (G a) Y) a (fonc (amix (G a) (M a) X Y (emb p) (prj p)) x)).
  now rewrite (amix_emb (G a) (M a)).
- intros X Y p. apply CONT_equal. extensionality z. destruct z as (a & x).
  change (sg A (fun a => ob (G a) X) a (fonc (prj (ar (G a) X Y p)) x) =
    sg A (fun a => ob (G a) X) a (fonc (amix (G a) (M a) Y X (prj p) (emb p)) x)).
  now rewrite (amix_prj (G a) (M a)).
- intros X h. apply CONT_equal. extensionality z. destruct z as (a & x).
  change (sg A (fun a => ob (G a) X) a (fonc (endo (G a) X h) x) =
    sg A (fun a => ob (G a) X) a (fonc (amix (G a) (M a) X X h h) x)).
  now rewrite (amix_endo (G a) (M a)).
- intro X. apply CONT_equal. extensionality z. destruct z as (a & x).
  change (sg A (fun a => ob (G a) X) a
      (fonc (amix (G a) (M a) X X (idC X) (idC X)) x) =
    sg A (fun a => ob (G a) X) a x).
  now rewrite (amix_id (G a) (M a)).
- intros X Y Z f f' g g'. apply CONT_equal. extensionality z.
  destruct z as (a & x).
  change (sg A (fun a => ob (G a) Z) a
      (fonc (amix (G a) (M a) X Z (ccomp f' f) (ccomp g g')) x) =
    sg A (fun a => ob (G a) Z) a
      (fonc (amix (G a) (M a) Y Z f' g') (fonc (amix (G a) (M a) X Y f g) x))).
  now rewrite (amix_comp (G a) (M a)).
Defined.

Definition amix_fun (G1 : ADM0) (G2 : PADM0) (M1 : AMIX G1) (M2 : AMIX G2) :
AMIX (fun_adm0 G1 G2).
Proof.
refine (@Build_AMIX (fun_adm0 G1 G2)
  (fun X Y f g =>
  fmapC (ob G1 X) (ob G1 Y) (pob0 G2 X) (pob0 G2 Y)
    (amix G1 M1 Y X g f) (amix G2 M2 X Y f g)) _ _ _ _ _).
- intros X Y p. rewrite <- (amix_prj G1 M1), <- (amix_emb G2 M2). mxf.
- intros X Y p. rewrite <- (amix_emb G1 M1), <- (amix_prj G2 M2). mxf.
- intros X h. rewrite <- (amix_endo G1 M1), <- (amix_endo G2 M2). mxf.
- intro X. rewrite (amix_id G1 M1), (amix_id G2 M2). mxf.
- intros X Y Z f f' g g'.
  rewrite (amix_comp G1 M1 Z Y X g' g f' f), (amix_comp G2 M2 X Y Z f f' g g').
  mxf.
Defined.

(* every functor built by the rules has the action *)
Theorem gf_mix (G : ADM0) : GF G -> exists M : AMIX G, True.
Proof.
induction 1 as [C | | G1 G2 _ (M1 & _) _ (M2 & _) | A G _ IH
  | G _ (M & _) | G1 G2 _ (M1 & _) _ (M2 & _)].
- now exists (amix_const C).
- now exists amix_par.
- now exists (amix_prod G1 G2 M1 M2).
- now exists (amix_fam A G
    (fun a => proj1_sig (constructive_indefinite_description _ (IH a)))).
- now exists (amix_lift G M).
- now exists (amix_fun G1 G2 M1 M2).
Qed.

(* the action for the functors of a family of unknowns *)
Section SysMix.

Variable I : Type.

Definition FMAP (X Y : I -> CPO) : Type := forall i, CONT (X i) (Y i).
Definition femb (X Y : I -> CPO) (p : FEP I X Y) : FMAP X Y :=
fun i => emb (p i).
Definition fprj (X Y : I -> CPO) (p : FEP I X Y) : FMAP Y X :=
fun i => prj (p i).
Definition fcomp (X Y Z : I -> CPO) (f' : FMAP Y Z) (f : FMAP X Y) : FMAP X Z :=
fun i => ccomp (f' i) (f i).

Record SMIX (G : SADM0 I) : Type := {
  smix : forall X Y : I -> CPO, FMAP X Y -> FMAP Y X ->
    CONT (sob I G X) (sob I G Y);
  smix_emb : forall (X Y : I -> CPO) (p : FEP I X Y),
    emb (sar I G X Y p) = smix X Y (femb X Y p) (fprj X Y p);
  smix_prj : forall (X Y : I -> CPO) (p : FEP I X Y),
    prj (sar I G X Y p) = smix Y X (fprj X Y p) (femb X Y p);
  smix_act : forall (X : I -> CPO) (h : FEND I X), sact I G X h = smix X X h h;
  smix_id : forall X : I -> CPO,
    smix X X (fend_id I X) (fend_id I X) = idC (sob I G X);
  smix_comp : forall (X Y Z : I -> CPO) (f : FMAP X Y) (f' : FMAP Y Z)
    (g : FMAP Y X) (g' : FMAP Z Y),
    smix X Z (fcomp X Y Z f' f) (fcomp Z Y X g g') =
    ccomp (smix Y Z f' g') (smix X Y f g)
}.

Definition smix_const (C : DCPO) : SMIX (sconst0 I C).
Proof.
refine (@Build_SMIX (sconst0 I C)
  (fun _ _ _ _ => idC C) _ _ _ _ _); intros; try reflexivity; mx.
Defined.

Definition smix_proj (j : I) : SMIX (sproj0 I j).
Proof.
refine (@Build_SMIX (sproj0 I j)
  (fun (X Y : I -> CPO) (f : FMAP X Y) (_ : FMAP Y X) => f j) _ _ _ _ _);
  intros; try reflexivity; mx.
Defined.

Definition smix_prod (G1 G2 : SADM0 I) (M1 : SMIX G1) (M2 : SMIX G2) :
SMIX (sprod0 I G1 G2).
Proof.
refine (@Build_SMIX (sprod0 I G1 G2)
  (fun X Y f g =>
  pmapC (sob I G1 X) (sob I G1 Y) (sob I G2 X) (sob I G2 Y)
    (smix G1 M1 X Y f g) (smix G2 M2 X Y f g)) _ _ _ _ _).
- intros X Y p. rewrite <- (smix_emb G1 M1), <- (smix_emb G2 M2). mx.
- intros X Y p. rewrite <- (smix_prj G1 M1), <- (smix_prj G2 M2). mx.
- intros X h. rewrite <- (smix_act G1 M1), <- (smix_act G2 M2). mx.
- intro X. rewrite (smix_id G1 M1), (smix_id G2 M2). mx.
- intros X Y Z f f' g g'.
  rewrite (smix_comp G1 M1), (smix_comp G2 M2). mx.
Defined.

Definition smix_lift (G : SADM0 I) (M : SMIX G) : SMIX (slift0 I G).
Proof.
refine (@Build_SMIX (slift0 I G)
  (fun X Y f g =>
  lmap (sob I G X) (sob I G Y) (smix G M X Y f g)) _ _ _ _ _).
- intros X Y p. rewrite <- (smix_emb G M). mx.
- intros X Y p. rewrite <- (smix_prj G M). mx.
- intros X h. rewrite <- (smix_act G M). mx.
- intro X. rewrite (smix_id G M). mx.
- intros X Y Z f f' g g'. rewrite (smix_comp G M). mx.
Defined.

Definition smix_fam (A : Type) (G : A -> SADM0 I) (M : forall a, SMIX (G a)) :
SMIX (sfam0 I A G).
Proof.
refine (@Build_SMIX (sfam0 I A G)
  (fun X Y f g =>
  sgmap A (fun a => sob I (G a) X) (fun a => sob I (G a) Y)
    (fun a => smix (G a) (M a) X Y f g)) _ _ _ _ _).
- intros X Y p. apply CONT_equal. extensionality z. destruct z as (a & x).
  change (sg A (fun a => sob I (G a) Y) a
      (fonc (emb (sar I (G a) X Y p)) x) =
    sg A (fun a => sob I (G a) Y) a
      (fonc (smix (G a) (M a) X Y (femb X Y p) (fprj X Y p)) x)).
  now rewrite (smix_emb (G a) (M a)).
- intros X Y p. apply CONT_equal. extensionality z. destruct z as (a & x).
  change (sg A (fun a => sob I (G a) X) a
      (fonc (prj (sar I (G a) X Y p)) x) =
    sg A (fun a => sob I (G a) X) a
      (fonc (smix (G a) (M a) Y X (fprj X Y p) (femb X Y p)) x)).
  now rewrite (smix_prj (G a) (M a)).
- intros X h. apply CONT_equal. extensionality z. destruct z as (a & x).
  change (sg A (fun a => sob I (G a) X) a (fonc (sact I (G a) X h) x) =
    sg A (fun a => sob I (G a) X) a (fonc (smix (G a) (M a) X X h h) x)).
  now rewrite (smix_act (G a) (M a)).
- intro X. apply CONT_equal. extensionality z. destruct z as (a & x).
  change (sg A (fun a => sob I (G a) X) a
      (fonc (smix (G a) (M a) X X (fend_id I X) (fend_id I X)) x) =
    sg A (fun a => sob I (G a) X) a x).
  now rewrite (smix_id (G a) (M a)).
- intros X Y Z f f' g g'. apply CONT_equal. extensionality z.
  destruct z as (a & x).
  change (sg A (fun a => sob I (G a) Z) a
      (fonc (smix (G a) (M a) X Z (fcomp X Y Z f' f) (fcomp Z Y X g g')) x) =
    sg A (fun a => sob I (G a) Z) a
      (fonc (smix (G a) (M a) Y Z f' g')
         (fonc (smix (G a) (M a) X Y f g) x))).
  now rewrite (smix_comp (G a) (M a)).
Defined.

Definition smix_fun (G1 : SADM0 I) (G2 : PSADM0 I)
(M1 : SMIX G1) (M2 : SMIX G2) : SMIX (sfun0 I G1 G2).
Proof.
refine (@Build_SMIX (sfun0 I G1 G2)
  (fun X Y f g =>
  fmapC (sob I G1 X) (sob I G1 Y) (spob0 I G2 X) (spob0 I G2 Y)
    (smix G1 M1 Y X g f) (smix G2 M2 X Y f g)) _ _ _ _ _).
- intros X Y p. rewrite <- (smix_prj G1 M1), <- (smix_emb G2 M2). mxf.
- intros X Y p. rewrite <- (smix_emb G1 M1), <- (smix_prj G2 M2). mxf.
- intros X h. rewrite <- (smix_act G1 M1), <- (smix_act G2 M2). mxf.
- intro X. rewrite (smix_id G1 M1), (smix_id G2 M2). mxf.
- intros X Y Z f f' g g'.
  rewrite (smix_comp G1 M1 Z Y X g' g f' f), (smix_comp G2 M2 X Y Z f f' g g').
  mxf.
Defined.

Definition smix_at (j : I) (G : ADM0) (M : AMIX G) : SMIX (sat0 I j G).
Proof.
refine (@Build_SMIX (sat0 I j G)
  (fun (X Y : I -> CPO) (f : FMAP X Y) (g : FMAP Y X) =>
  amix G M (X j) (Y j) (f j) (g j)) _ _ _ _ _).
- intros X Y p. exact (amix_emb G M (X j) (Y j) (p j)).
- intros X Y p. exact (amix_prj G M (X j) (Y j) (p j)).
- intros X h. exact (amix_endo G M (X j) (h j)).
- intro X. exact (amix_id G M (X j)).
- intros X Y Z f f' g g'.
  exact (amix_comp G M (X j) (Y j) (Z j) (f j) (f' j) (g j) (g' j)).
Defined.

(* every functor built by the rules has the action *)
Theorem sgf_mix (G : SADM0 I) : SGF I G -> exists M : SMIX G, True.
Proof.
induction 1 as [C | j | G1 G2 _ (M1 & _) _ (M2 & _) | A G _ IH
  | G _ (M & _) | G1 G2 _ (M1 & _) _ (M2 & _) | j G HG].
- now exists (smix_const C).
- now exists (smix_proj j).
- now exists (smix_prod G1 G2 M1 M2).
- now exists (smix_fam A G
    (fun a => proj1_sig (constructive_indefinite_description _ (IH a)))).
- now exists (smix_lift G M).
- now exists (smix_fun G1 G2 M1 M2).
- destruct (gf_mix G HG) as (M & _). now exists (smix_at j G M).
Qed.

End SysMix.
