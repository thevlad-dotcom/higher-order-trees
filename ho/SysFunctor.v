(* Domain functors of a family of CPOs, by rules, and systems of equations. *)
From HO Require Export SysEqGen DomainFunctor.

Unset Implicit Arguments.

Section SysFunctor.

(* the indices of the unknowns *)
Variable I : Type.

(* the rules: const, proj, prod, sum, lift, fun, and G at the unknown j *)
Inductive SGF : SADM0 I -> Prop :=
| SGF_const : forall C : DCPO, SGF (sconst0 I C)
| SGF_proj : forall j : I, SGF (sproj0 I j)
| SGF_prod : forall G1 G2 : SADM0 I,
    SGF G1 -> SGF G2 -> SGF (sprod0 I G1 G2)
| SGF_sum : forall (A : Type) (G : A -> SADM0 I),
    (forall a, SGF (G a)) -> SGF (sfam0 I A G)
| SGF_lift : forall G : SADM0 I, SGF G -> SGF (slift0 I G)
| SGF_fun : forall (G1 : SADM0 I) (G2 : PSADM0 I),
    SGF G1 -> SGF G2 -> SGF (sfun0 I G1 G2)
| SGF_at : forall (j : I) (G : ADM0), GF G -> SGF (sat0 I j G).

(* a domain functor of a family: a member of the class *)
Record SADM : Type := { sraw :> SADM0 I; in_SGF : SGF sraw }.

(* a CPO-valued domain functor of a family *)
Record PSADM : Type := {
  spa :> SADM;
  spab : forall X : I -> CPO, sob I spa X;
  spab_least : forall (X : I -> CPO) (x : sob I spa X), spab X <= x
}.

Definition psadm0 (G : PSADM) : PSADM0 I :=
{| spa0 := sraw (spa G); spab0 := spab G; spab_least0 := spab_least G |}.

Coercion psadm0 : PSADM >-> PSADM0.

Definition spob (G : PSADM) (X : I -> CPO) : CPO := spob0 I G X.

(* the constructions, as members of the class *)
Definition sconst (C : DCPO) : SADM :=
{| sraw := sconst0 I C; in_SGF := SGF_const C |}.

Definition sproj (j : I) : SADM :=
{| sraw := sproj0 I j; in_SGF := SGF_proj j |}.

Definition sproj_p (j : I) : PSADM :=
{| spa := sproj j; spab := spab0 I (sproj_p0 I j);
   spab_least := spab_least0 I (sproj_p0 I j) |}.

Definition sprod (G1 G2 : SADM) : SADM :=
{| sraw := sprod0 I G1 G2;
   in_SGF := SGF_prod G1 G2 (in_SGF G1) (in_SGF G2) |}.

Definition slift (G : SADM) : SADM :=
{| sraw := slift0 I G; in_SGF := SGF_lift G (in_SGF G) |}.

Definition slift_p (G : SADM) : PSADM :=
{| spa := slift G; spab := spab0 I (slift_p0 I G);
   spab_least := spab_least0 I (slift_p0 I G) |}.

Definition sfam (A : Type) (G : A -> SADM) : SADM :=
{| sraw := sfam0 I A (fun a => sraw (G a));
   in_SGF := SGF_sum A (fun a => sraw (G a)) (fun a => in_SGF (G a)) |}.

(* the binary sum: the sum of the family indexed by bool, true on the left *)
Definition ssum (G1 G2 : SADM) : SADM :=
sfam bool (fun b => if b then G1 else G2).

Definition sfun (G1 : SADM) (G2 : PSADM) : SADM :=
{| sraw := sfun0 I G1 G2; in_SGF := SGF_fun G1 G2 (in_SGF G1) (in_SGF G2) |}.

Definition sfun_p (G1 : SADM) (G2 : PSADM) : PSADM :=
{| spa := sfun G1 G2; spab := spab0 I (sfun_p0 I G1 G2);
   spab_least := spab_least0 I (sfun_p0 I G1 G2) |}.

(* a domain functor applied to the unknown of index j *)
Definition sat (j : I) (G : ADM) : SADM :=
{| sraw := sat0 I j G; in_SGF := SGF_at j G (in_GF G) |}.

Section Rules.

Variables X Y : I -> CPO.
Variable q : FEP I X Y.
Variable h : FEND I X.

(* the action on families of CPOs, rule by rule *)
Lemma sob_const (C : DCPO) : sob I (sconst C) X = C.
Proof. reflexivity. Qed.

Lemma sob_proj (j : I) : sob I (sproj j) X = X j.
Proof. reflexivity. Qed.

Lemma sob_prod (G1 G2 : SADM) :
sob I (sprod G1 G2) X = PROD_DCPO (sob I G1 X) (sob I G2 X).
Proof. reflexivity. Qed.

Lemma sob_sum (A : Type) (G : A -> SADM) :
sob I (sfam A G) X = SG_DCPO A (fun a => sob I (G a) X).
Proof. reflexivity. Qed.

Lemma sob_lift (G : SADM) : sob I (slift G) X = LIFT_DCPO (sob I G X).
Proof. reflexivity. Qed.

Lemma sob_fun (G1 : SADM) (G2 : PSADM) :
sob I (sfun G1 G2) X = CONT_DCPO (sob I G1 X) (spob G2 X).
Proof. reflexivity. Qed.

Lemma sob_at (j : I) (G : ADM) : sob I (sat j G) X = ob G (X j).
Proof. reflexivity. Qed.

(* the action on families of embedding-projection pairs, rule by rule *)
Lemma sar_const (C : DCPO) : sar I (sconst C) X Y q = ep_id C.
Proof. reflexivity. Qed.

Lemma sar_proj (j : I) : sar I (sproj j) X Y q = q j.
Proof. reflexivity. Qed.

Lemma sar_prod (G1 G2 : SADM) :
sar I (sprod G1 G2) X Y q =
prod_ep (sob I G1 X) (sob I G1 Y) (sob I G2 X) (sob I G2 Y)
  (sar I G1 X Y q) (sar I G2 X Y q).
Proof. reflexivity. Qed.

Lemma sar_sum (A : Type) (G : A -> SADM) :
sar I (sfam A G) X Y q =
fam_ep A (fun a => sob I (G a) X) (fun a => sob I (G a) Y)
  (fun a => sar I (G a) X Y q).
Proof. reflexivity. Qed.

Lemma sar_lift (G : SADM) :
sar I (slift G) X Y q = lift_ep (sob I G X) (sob I G Y) (sar I G X Y q).
Proof. reflexivity. Qed.

Lemma sar_fun (G1 : SADM) (G2 : PSADM) :
sar I (sfun G1 G2) X Y q =
fun_ep (sob I G1 X) (sob I G1 Y) (spob G2 X) (spob G2 Y)
  (sar I G1 X Y q) (sar I G2 X Y q).
Proof. reflexivity. Qed.

(* the action on families of continuous functions, rule by rule *)
Lemma sact_const (C : DCPO) : sact I (sconst C) X h = idC C.
Proof. reflexivity. Qed.

Lemma sact_proj (j : I) : sact I (sproj j) X h = h j.
Proof. reflexivity. Qed.

Lemma sact_prod (G1 G2 : SADM) (u1 : sob I G1 X) (u2 : sob I G2 X) :
fonc (sact I (sprod G1 G2) X h) (u1, u2) =
(fonc (sact I G1 X h) u1, fonc (sact I G2 X h) u2).
Proof. reflexivity. Qed.

Lemma sact_sum (A : Type) (G : A -> SADM) (a : A) (u : sob I (G a) X) :
fonc (sact I (sfam A G) X h) (sg A (fun a => sob I (G a) X) a u) =
sg A (fun a => sob I (G a) X) a (fonc (sact I (G a) X h) u).
Proof. reflexivity. Qed.

Lemma sact_lift (G : SADM) (u : sob I G X) :
fonc (sact I (slift G) X h) (lift u) = lift (fonc (sact I G X h) u).
Proof. reflexivity. Qed.

Lemma sact_lift_bot (G : SADM) :
fonc (sact I (slift G) X h) lbot = lbot.
Proof. reflexivity. Qed.

Lemma sact_fun (G1 : SADM) (G2 : PSADM)
(u : CONT (sob I G1 X) (spob G2 X)) :
fonc (sact I (sfun G1 G2) X h) u =
ccomp (sact I G2 X h) (ccomp u (sact I G1 X h)).
Proof. reflexivity. Qed.

End Rules.

(* the three properties of the action on continuous functions *)
Lemma SGF_act_id (G : SADM) (X : I -> CPO) :
sact I G X (fend_id I X) = idC (sob I G X).
Proof. apply sact_id. Qed.

Lemma SGF_act_mono (G : SADM) (X : I -> CPO) (h h' : FEND I X) :
(forall i x, fonc (h i) x <= fonc (h' i) x) ->
forall u, fonc (sact I G X h) u <= fonc (sact I G X h') u.
Proof. apply sact_mono. Qed.

Lemma SGF_act_round (G : SADM) (X Y : I -> CPO) (q : FEP I Y X) :
sact I G X (fround I X Y q) =
ccomp (emb (sar I G Y X q)) (prj (sar I G Y X q)).
Proof. apply sact_round. Qed.

(* a system: one CPO-valued domain functor for every index *)
Variable G : I -> PSADM.

Definition SF (X : I -> CPO) (i : I) : CPO := spob (G i) X.

Definition SFep (X Y : I -> CPO) (p : FEP I X Y) : FEP I (SF X) (SF Y) :=
fun i => sar I (G i) X Y p.

Definition SFact (X : I -> CPO) (h : FEND I X) : FEND I (SF X) :=
fun i => sact I (G i) X h.

Lemma SFep_id (X : I -> CPO) (i : I) :
SFep X X (fep_id I X) i = ep_id (SF X i).
Proof. exact (sar_id I (G i) X). Qed.

Lemma SFep_comp (X Y Z : I -> CPO) (p : FEP I X Y) (q : FEP I Y Z) (i : I) :
ep_comp (SF X i) (SF Y i) (SF Z i) (SFep X Y p i) (SFep Y Z q i) =
SFep X Z (fep_comp I X Y Z p q) i.
Proof. exact (sar_comp I (G i) X Y Z p q). Qed.

Lemma SFep_lub (X : I -> CPO) (Y : nat -> I -> CPO)
(q : forall n, FEP I (Y n) X) : incr I X Y q -> tends I X Y q ->
forall (i : I) (s : SF X i), is_lub (fun y => exists n,
   y = fonc (emb (SFep (Y n) X (q n) i))
         (fonc (prj (SFep (Y n) X (q n) i)) s)) s.
Proof. intros Hle Hlub i s. exact (sar_lub I (G i) X Y q Hle Hlub s). Qed.

Lemma SFact_mono (X : I -> CPO) (h h' : FEND I X) :
(forall i x, fonc (h i) x <= fonc (h' i) x) ->
forall i u, fonc (SFact X h i) u <= fonc (SFact X h' i) u.
Proof. intros H i u. exact (sact_mono I (G i) X h h' H u). Qed.

Lemma SFact_round (X Y : I -> CPO) (q : FEP I Y X) (i : I) :
SFact X (fround I X Y q) i =
ccomp (emb (SFep Y X q i)) (prj (SFep Y X q i)).
Proof. exact (sact_round I (G i) X Y q). Qed.

(* the solution of the system *)
Definition ST : I -> CPO := sT I SF SFep.

(* fold and unfold, at every index *)
Definition Sfold (i : I) : CONT (SF ST i) (ST i) :=
sfoldC I SF SFep SFep_comp i.

Definition Sunfold (i : I) : CONT (ST i) (SF ST i) :=
sunfoldC I SF SFep SFep_comp i.

(* ST i is in continuous bijection with G i applied to ST *)
Theorem sys_fold_unfold (i : I) (t : ST i) :
fonc (Sfold i) (fonc (Sunfold i) t) = t.
Proof. exact (sfold_unfold I SF SFep SFep_comp i t). Qed.

Theorem sys_unfold_fold (i : I) (s : SF ST i) :
fonc (Sunfold i) (fonc (Sfold i) s) = s.
Proof. exact (sunfold_fold I SF SFep SFep_comp SFep_lub i s). Qed.

(* delta h = fold after the action on h after unfold, at every index *)
Definition Sdelta (h : FEND I ST) : FEND I ST :=
fun i => ccomp (Sfold i) (ccomp (sact I (G i) ST h) (Sunfold i)).

(* canonicity: the identities are the least fixed point of delta *)
Theorem sys_delta_id : Sdelta (fend_id I ST) = fend_id I ST.
Proof.
exact (sdelta_id I SF SFep SFep_id SFep_comp SFact SFact_round).
Qed.

Theorem sys_delta_least (h : FEND I ST) :
(forall i x, fonc (Sdelta h i) x <= fonc (h i) x) ->
forall i x, x <= fonc (h i) x.
Proof.
exact (proj2 (sys_canonical I SF SFep SFep_id SFep_comp SFep_lub
  SFact SFact_mono SFact_round) h).
Qed.

(* canonicity at one index, the other functions being identities *)
Theorem sys_delta_least_at (e : I) (h : FEND I ST) :
(forall j, j = e \/ h j = idC (ST j)) ->
(forall x, fonc (Sdelta h e) x <= fonc (h e) x) ->
forall x, x <= fonc (h e) x.
Proof.
exact (sys_canonical_at I SF SFep SFep_comp SFep_lub
  SFact SFact_mono SFact_round e h).
Qed.

(* id is below h if, at every index, h is above delta h or above id *)
Theorem sys_delta_least_mixed (h : FEND I ST) :
(forall i, (forall x, fonc (Sdelta h i) x <= fonc (h i) x) \/
           (forall x, x <= fonc (h i) x)) ->
forall i x, x <= fonc (h i) x.
Proof.
exact (sys_least I SF SFep SFep_comp SFep_lub
  SFact SFact_mono SFact_round h).
Qed.

(* the iterates of delta from the least functions *)
Definition Sbot : FEND I ST := sbot I SF SFep.

Definition Siter (n : nat) : FEND I ST :=
nat_rect (fun _ => FEND I ST) Sbot (fun _ h => Sdelta h) n.

(* every element is the lub of its images by the iterates *)
Theorem sys_iter_lub (i : I) (x : ST i) :
is_lub (fun y => exists n, y = fonc (Siter n i) x) x.
Proof.
exact (siter_lub I SF SFep SFep_comp SFep_lub SFact SFact_round i x).
Qed.

End SysFunctor.
