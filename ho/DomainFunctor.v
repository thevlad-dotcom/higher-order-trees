(* The class of domain functors, by its rules, and their actions. *)
From HO Require Export AdmProd.

Unset Implicit Arguments.

(* the six rules: const, id, prod, sum of a family, lift, fun *)
Inductive GF : ADM0 -> Prop :=
| GF_const : forall C : DCPO, GF (const_adm0 C)
| GF_id : GF par_adm0
| GF_prod : forall G1 G2 : ADM0, GF G1 -> GF G2 -> GF (prod_adm0 G1 G2)
| GF_sum : forall (A : Type) (G : A -> ADM0),
    (forall a, GF (G a)) -> GF (fam_adm0 A G)
| GF_lift : forall G : ADM0, GF G -> GF (lift_adm0 G)
| GF_fun : forall (G1 : ADM0) (G2 : PADM0),
    GF G1 -> GF G2 -> GF (fun_adm0 G1 G2).

(* a domain functor: a member of the class *)
Record ADM : Type := { raw :> ADM0; in_GF : GF raw }.

(* a pointed domain functor: its values have a least element *)
Record PADM : Type := {
  pa :> ADM;
  pab : forall X : CPO, ob pa X;
  pab_least : forall (X : CPO) (x : ob pa X), pab X <= x
}.

Definition padm0 (G : PADM) : PADM0 :=
{| pa0 := raw (pa G); pab0 := pab G; pab_least0 := pab_least G |}.

Coercion padm0 : PADM >-> PADM0.

Definition pob (G : PADM) (X : CPO) : CPO := pob0 G X.

(* the constructions, as members of the class *)
Definition const_adm (C : DCPO) : ADM :=
{| raw := const_adm0 C; in_GF := GF_const C |}.

Definition par_adm : ADM := {| raw := par_adm0; in_GF := GF_id |}.

Definition par_padm : PADM :=
{| pa := par_adm; pab := pab0 par_padm0; pab_least := pab_least0 par_padm0 |}.

Definition prod_adm (G1 G2 : ADM) : ADM :=
{| raw := prod_adm0 G1 G2; in_GF := GF_prod G1 G2 (in_GF G1) (in_GF G2) |}.

Definition lift_adm (G : ADM) : ADM :=
{| raw := lift_adm0 G; in_GF := GF_lift G (in_GF G) |}.

Definition lift_padm (G : ADM) : PADM :=
{| pa := lift_adm G; pab := pab0 (lift_padm0 G);
   pab_least := pab_least0 (lift_padm0 G) |}.

Definition fam_adm (A : Type) (G : A -> ADM) : ADM :=
{| raw := fam_adm0 A (fun a => raw (G a));
   in_GF := GF_sum A (fun a => raw (G a)) (fun a => in_GF (G a)) |}.

(* the binary sum: the sum of the family indexed by bool, true on the left *)
Definition sum_adm (G1 G2 : ADM) : ADM :=
fam_adm bool (fun b => if b then G1 else G2).

(* the summands of the binary sum at X *)
Definition sum_fam (G1 G2 : ADM) (X : CPO) (b : bool) : DCPO :=
ob (raw (if b then G1 else G2)) X.

Definition fun_adm (G1 : ADM) (G2 : PADM) : ADM :=
{| raw := fun_adm0 G1 G2; in_GF := GF_fun G1 G2 (in_GF G1) (in_GF G2) |}.

Definition fun_padm (G1 : ADM) (G2 : PADM) : PADM :=
{| pa := fun_adm G1 G2; pab := pab0 (fun_padm0 G1 G2);
   pab_least := pab_least0 (fun_padm0 G1 G2) |}.

Section Rules.

Variables X Y : CPO.
Variable q : EP X Y.

(* the action on objects, rule by rule *)
Lemma ob_const (C : DCPO) : ob (const_adm C) X = C.
Proof. reflexivity. Qed.

Lemma ob_id : ob par_adm X = X.
Proof. reflexivity. Qed.

Lemma ob_prod (G1 G2 : ADM) :
ob (prod_adm G1 G2) X = PROD_DCPO (ob G1 X) (ob G2 X).
Proof. reflexivity. Qed.

Lemma ob_sum (A : Type) (G : A -> ADM) :
ob (fam_adm A G) X = SG_DCPO A (fun a => ob (G a) X).
Proof. reflexivity. Qed.

Lemma ob_sum2 (G1 G2 : ADM) :
ob (sum_adm G1 G2) X = SG_DCPO bool (sum_fam G1 G2 X).
Proof. reflexivity. Qed.

Lemma ob_lift (G : ADM) : ob (lift_adm G) X = LIFT_DCPO (ob G X).
Proof. reflexivity. Qed.

Lemma ob_fun (G1 : ADM) (G2 : PADM) :
ob (fun_adm G1 G2) X = CONT_DCPO (ob G1 X) (pob G2 X).
Proof. reflexivity. Qed.

(* the action on embedding-projection pairs, rule by rule *)
Lemma ar_const (C : DCPO) : ar (const_adm C) X Y q = ep_id C.
Proof. reflexivity. Qed.

Lemma ar_par : ar par_adm X Y q = q.
Proof. reflexivity. Qed.

Lemma ar_prod (G1 G2 : ADM) :
ar (prod_adm G1 G2) X Y q =
prod_ep (ob G1 X) (ob G1 Y) (ob G2 X) (ob G2 Y) (ar G1 X Y q) (ar G2 X Y q).
Proof. reflexivity. Qed.

Lemma ar_sum (A : Type) (G : A -> ADM) :
ar (fam_adm A G) X Y q =
fam_ep A (fun a => ob (G a) X) (fun a => ob (G a) Y) (fun a => ar (G a) X Y q).
Proof. reflexivity. Qed.

Lemma ar_lift (G : ADM) :
ar (lift_adm G) X Y q = lift_ep (ob G X) (ob G Y) (ar G X Y q).
Proof. reflexivity. Qed.

Lemma ar_fun (G1 : ADM) (G2 : PADM) :
ar (fun_adm G1 G2) X Y q =
fun_ep (ob G1 X) (ob G1 Y) (pob G2 X) (pob G2 Y) (ar G1 X Y q) (ar G2 X Y q).
Proof. reflexivity. Qed.

(* the action on continuous endofunctions, rule by rule *)
Variable h : CONT X X.

Lemma endo_const (C : DCPO) : endo (const_adm C) X h = idC C.
Proof. reflexivity. Qed.

Lemma endo_par : endo par_adm X h = h.
Proof. reflexivity. Qed.

Lemma endo_prod (G1 G2 : ADM) :
endo (prod_adm G1 G2) X h =
pmC (ob G1 X) (ob G1 X) (ob G2 X) (ob G2 X) (endo G1 X h) (endo G2 X h).
Proof. reflexivity. Qed.

Lemma endo_sum (A : Type) (G : A -> ADM) :
endo (fam_adm A G) X h =
sgmap A (fun a => ob (G a) X) (fun a => ob (G a) X) (fun a => endo (G a) X h).
Proof. reflexivity. Qed.

Lemma endo_lift (G : ADM) :
endo (lift_adm G) X h = lmap (ob G X) (ob G X) (endo G X h).
Proof. reflexivity. Qed.

Lemma endo_fun (G1 : ADM) (G2 : PADM) :
endo (fun_adm G1 G2) X h =
cmC (ob G1 X) (ob G1 X) (pob G2 X) (pob G2 X) (endo G1 X h) (endo G2 X h).
Proof. reflexivity. Qed.

End Rules.

(* a domain functor preserves identities and composition *)
Lemma GF_ar_id (G : ADM) (X : CPO) :
ar G X X (ep_id X) = ep_id (ob G X).
Proof. apply ar_id. Qed.

Lemma GF_ar_comp (G : ADM) (X Y Z : CPO) (p : EP X Y) (q : EP Y Z) :
ep_comp (ob G X) (ob G Y) (ob G Z) (ar G X Y p) (ar G Y Z q) =
ar G X Z (ep_comp X Y Z p q).
Proof. apply ar_comp. Qed.
