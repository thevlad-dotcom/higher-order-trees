From Stdlib Require Import FunctionalExtensionality.
From HO Require Export LocalCont SysAdm DomEqExamples.

Unset Implicit Arguments.

(* functors of one unknown that act on pairs of continuous functions *)
Record LCF : Type := {
  lob : CPO -> DCPO;
  lact : forall X Y : CPO, CONT X Y -> CONT Y X -> CONT (lob X) (lob Y);
  lact_id : forall X : CPO, lact X X (idC X) (idC X) = idC (lob X);
  lact_comp : forall (X Y Z : CPO) (f : CONT X Y) (g : CONT Y X)
    (f' : CONT Y Z) (g' : CONT Z Y),
    lact X Z (ccomp f' f) (ccomp g g') = ccomp (lact Y Z f' g') (lact X Y f g);
  lact_cont : forall X Y : CPO,
    is_continuous (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
      (P2 := CONT_DCPO (lob X) (lob Y)) (fun p => lact X Y (fst p) (snd p))
}.

(* the action is continuous at every element *)
Lemma lact_cont_at (G : LCF) (X Y : CPO) (x : lob G X) :
is_continuous (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
  (P2 := lob G Y) (fun p => fonc (lact G X Y (fst p) (snd p)) x).
Proof.
exact (comp_is_continuous
  (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
  (P2 := CONT_DCPO (lob G X) (lob G Y)) (P3 := lob G Y)
  (fun k : CONT (lob G X) (lob G Y) => fonc k x)
  (fun p => lact G X Y (fst p) (snd p))
  (eval_at_continuous (lob G X) (lob G Y) x) (lact_cont G X Y)).
Qed.

(* continuity at every element is enough *)
Lemma cont_from_at (X Y : CPO) (A B : DCPO)
  (H : CONT X Y -> CONT Y X -> CONT A B) :
(forall x : A,
  is_continuous (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X)) (P2 := B)
    (fun p => fonc (H (fst p) (snd p)) x)) ->
is_continuous (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
  (P2 := CONT_DCPO A B) (fun p => H (fst p) (snd p)).
Proof.
intro Hx.
apply (fonc_enough_for_cont
  (A := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X)) (B := A) (C := B)).
apply (exp_is_continuous
  (P := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X)) (A := A) (B := B)).
exact Hx.
Qed.

(* rule (const): a constant DCPO *)
Definition lconst (D : DCPO) : LCF.
Proof.
refine {| lob := fun _ => D; lact := fun _ _ _ _ => idC D |}.
- reflexivity.
- intros. apply CONT_equal. reflexivity.
- intros X Y.
  exact (cst_is_continuous
    (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
    (P2 := CONT_DCPO D D) (idC D)).
Defined.

(* rule (proj), for one unknown: the unknown itself *)
Definition lvar : LCF.
Proof.
refine {| lob := fun X : CPO => X; lact := fun _ _ f _ => f |}.
- reflexivity.
- reflexivity.
- intros X Y.
  exact (fst_is_continuous (CONT_DCPO X Y) (CONT_DCPO Y X)).
Defined.

(* rule (lift) *)
Section RLift.

Variable G : LCF.

Definition llift_act (X Y : CPO) (f : CONT X Y) (g : CONT Y X) :
CONT (LIFT_DCPO (lob G X)) (LIFT_DCPO (lob G Y)) :=
lmap (lob G X) (lob G Y) (lact G X Y f g).

Definition llift : LCF.
Proof.
refine {| lob := fun X => LIFT_DCPO (lob G X); lact := llift_act |}.
- intro X. apply CONT_equal. extensionality z. destruct z as [x | ].
  + cbn. now rewrite (lact_id G).
  + reflexivity.
- intros X Y Z f g f' g'. apply CONT_equal. extensionality z.
  destruct z as [x | ].
  + cbn. now rewrite (lact_comp G).
  + reflexivity.
- intros X Y. apply (cont_from_at X Y _ _ (llift_act X Y)).
  intro z. destruct z as [x | ].
  + exact (comp_is_continuous
      (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
      (P2 := lob G Y) (P3 := LIFT_DCPO (lob G Y)) lift
      (fun p => fonc (lact G X Y (fst p) (snd p)) x)
      (lift_continuous (lob G Y)) (lact_cont_at G X Y x)).
  + exact (cst_is_continuous
      (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
      (P2 := LIFT_DCPO (lob G Y)) lbot).
Defined.

End RLift.

(* rule (sum) *)
Section RSum.

Variable A : Type.
Variable G : A -> LCF.

Definition lsum_act (X Y : CPO) (f : CONT X Y) (g : CONT Y X) :
CONT (SG_DCPO A (fun a => lob (G a) X)) (SG_DCPO A (fun a => lob (G a) Y)) :=
sgmap A (fun a => lob (G a) X) (fun a => lob (G a) Y)
  (fun a => lact (G a) X Y f g).

Definition lsum : LCF.
Proof.
refine {| lob := fun X => SG_DCPO A (fun a => lob (G a) X);
          lact := lsum_act |}.
- intro X. apply CONT_equal. extensionality z. destruct z as (a & x).
  cbn. unfold sgmap_fun. cbn. now rewrite (lact_id (G a)).
- intros X Y Z f g f' g'. apply CONT_equal. extensionality z.
  destruct z as (a & x).
  cbn. unfold sgmap_fun. cbn. now rewrite (lact_comp (G a)).
- intros X Y. apply (cont_from_at X Y _ _ (lsum_act X Y)).
  intro z. destruct z as (a & x).
  exact (comp_is_continuous
    (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
    (P2 := lob (G a) Y) (P3 := SG_DCPO A (fun a => lob (G a) Y))
    (sg A (fun a => lob (G a) Y) a)
    (fun p => fonc (lact (G a) X Y (fst p) (snd p)) x)
    (sg_continuous A (fun a => lob (G a) Y) a) (lact_cont_at (G a) X Y x)).
Defined.

End RSum.

(* rule (prod) *)
Section RProd.

Variables G1 G2 : LCF.

Local Abbreviation PO X := (PROD_DCPO (lob G1 X) (lob G2 X)).

Definition lprod_act (X Y : CPO) (f : CONT X Y) (g : CONT Y X) :
CONT (PO X) (PO Y) :=
pmapC (lob G1 X) (lob G1 Y) (lob G2 X) (lob G2 Y)
  (lact G1 X Y f g) (lact G2 X Y f g).

Definition lprod : LCF.
Proof.
refine {| lob := fun X => PO X; lact := lprod_act |}.
- intro X. apply CONT_equal. extensionality z. destruct z as (x1 & x2).
  cbn. unfold pmap_fun. cbn. now rewrite (lact_id G1), (lact_id G2).
- intros X Y Z f g f' g'. apply CONT_equal. extensionality z.
  destruct z as (x1 & x2). cbn. unfold pmap_fun. cbn.
  now rewrite (lact_comp G1), (lact_comp G2).
- intros X Y. apply (cont_from_at X Y _ _ (lprod_act X Y)).
  intro z. destruct z as (x1 & x2).
  exact (pairing_is_continuous
    (PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X)) (lob G1 Y) (lob G2 Y)
    (fun p => fonc (lact G1 X Y (fst p) (snd p)) x1)
    (fun p => fonc (lact G2 X Y (fst p) (snd p)) x2)
    (lact_cont_at G1 X Y x1) (lact_cont_at G2 X Y x2)).
Defined.

End RProd.

(* functors whose values have a least element *)
Record PLCF : Type := {
  pl :> LCF;
  plb : forall X : CPO, lob pl X;
  plb_least : forall (X : CPO) (x : lob pl X), plb X <= x
}.

Definition plob (G : PLCF) (X : CPO) : CPO :=
{| dcpo_cpo := lob G X; bot := plb G X; bot_least := plb_least G X |}.

Definition pvar : PLCF :=
{| pl := lvar; plb := fun X : CPO => @bot X;
   plb_least := fun X : CPO => @bot_least X |}.

Definition pconst (C : CPO) : PLCF :=
{| pl := lconst C; plb := fun _ => @bot C; plb_least := fun _ => @bot_least C |}.

Definition plift (G : LCF) : PLCF :=
{| pl := llift G; plb := fun X => @lbot (lob G X);
   plb_least := fun X => @bot_least (LIFT_CPO (lob G X)) |}.

Definition pprod (G1 G2 : PLCF) : PLCF :=
{| pl := lprod G1 G2;
   plb := fun X => (plb G1 X, plb G2 X);
   plb_least := fun X x =>
     conj (plb_least G1 X (fst x)) (plb_least G2 X (snd x)) |}.

(* composition is continuous in its two arguments *)
Lemma ccomp_joint (X Y Z : DCPO) :
is_continuous (P1 := PROD_DCPO (CONT_DCPO Y Z) (CONT_DCPO X Y))
  (P2 := CONT_DCPO X Z) (fun q => ccomp (fst q) (snd q)).
Proof.
apply (argwise_continuous (A := CONT_DCPO Y Z) (B := CONT_DCPO X Y)
  (C := CONT_DCPO X Z) (fun q => ccomp (fst q) (snd q))).
- intro k. exact (ccomp_continuous_arg X Y Z k).
- intro c. exact (ccomp_continuous_fst X Y Z c).
Qed.

(* rule (fun) *)
Section RFun.

Variable G1 : LCF.
Variable G2 : PLCF.

Local Abbreviation FO X := (CONT_DCPO (lob G1 X) (plob G2 X)).

Definition lfun_act (X Y : CPO) (f : CONT X Y) (g : CONT Y X) :
CONT (FO X) (FO Y) :=
fmapC (lob G1 X) (lob G1 Y) (plob G2 X) (plob G2 Y)
  (lact G1 Y X g f) (lact G2 X Y f g).

Lemma lfun_swap_cont (X Y : CPO) :
is_continuous (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
  (P2 := CONT_DCPO (lob G1 Y) (lob G1 X))
  (fun p => lact G1 Y X (snd p) (fst p)).
Proof.
exact (comp_is_continuous
  (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
  (P2 := PROD_DCPO (CONT_DCPO Y X) (CONT_DCPO X Y))
  (P3 := CONT_DCPO (lob G1 Y) (lob G1 X))
  (fun q => lact G1 Y X (fst q) (snd q)) (fun p => (snd p, fst p))
  (lact_cont G1 Y X)
  (pairing_is_continuous (PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
     (CONT_DCPO Y X) (CONT_DCPO X Y) snd fst
     (snd_is_continuous (CONT_DCPO X Y) (CONT_DCPO Y X))
     (fst_is_continuous (CONT_DCPO X Y) (CONT_DCPO Y X)))).
Qed.

Definition lfun : LCF.
Proof.
refine {| lob := fun X => FO X; lact := lfun_act |}.
- intro X. apply CONT_equal. extensionality k.
  cbn. unfold fm. rewrite (lact_id G1), (lact_id G2).
  apply CONT_equal. reflexivity.
- intros X Y Z f g f' g'. apply CONT_equal. extensionality k.
  cbn. unfold fm.
  rewrite (lact_comp G2 X Y Z f g f' g'), (lact_comp G1 Z Y X g' f' g f).
  apply CONT_equal. reflexivity.
- intros X Y. apply (cont_from_at X Y _ _ (lfun_act X Y)).
  intro k.
  exact (comp_is_continuous
    (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
    (P2 := PROD_DCPO (CONT_DCPO (lob G2 X) (lob G2 Y))
             (CONT_DCPO (lob G1 Y) (lob G2 X)))
    (P3 := CONT_DCPO (lob G1 Y) (lob G2 Y))
    (fun q => ccomp (fst q) (snd q))
    (fun p => (lact G2 X Y (fst p) (snd p),
               ccomp k (lact G1 Y X (snd p) (fst p))))
    (ccomp_joint (lob G1 Y) (lob G2 X) (lob G2 Y))
    (pairing_is_continuous (PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
       (CONT_DCPO (lob G2 X) (lob G2 Y)) (CONT_DCPO (lob G1 Y) (lob G2 X))
       (fun p => lact G2 X Y (fst p) (snd p))
       (fun p => ccomp k (lact G1 Y X (snd p) (fst p)))
       (lact_cont G2 X Y)
       (comp_is_continuous
          (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
          (P2 := CONT_DCPO (lob G1 Y) (lob G1 X))
          (P3 := CONT_DCPO (lob G1 Y) (lob G2 X))
          (fun c => ccomp k c) (fun p => lact G1 Y X (snd p) (fst p))
          (ccomp_continuous_arg (lob G1 Y) (lob G1 X) (lob G2 X) k)
          (lfun_swap_cont X Y)))).
Defined.

Definition pfun : PLCF :=
{| pl := lfun;
   plb := fun X => @bot (CONT_CPO (lob G1 X) (plob G2 X));
   plb_least := fun X => @bot_least (CONT_CPO (lob G1 X) (plob G2 X)) |}.

End RFun.

(* a functor built by the rules is locally continuous: solution, canonicity *)
Section RuleSolution.

Variable G : PLCF.

Definition rF (X : CPO) : CPO := plob G X.

Definition rFa (X Y : CPO) (f : CONT X Y) (g : CONT Y X) :
CONT (rF X) (rF Y) := lact G X Y f g.

Lemma rFa_id (X : CPO) : rFa X X (idC X) (idC X) = idC (rF X).
Proof.
exact (lact_id G X).
Qed.

Lemma rFa_comp (X Y Z : CPO) (f : CONT X Y) (g : CONT Y X)
  (f' : CONT Y Z) (g' : CONT Z Y) :
rFa X Z (ccomp f' f) (ccomp g g') = ccomp (rFa Y Z f' g') (rFa X Y f g).
Proof.
exact (lact_comp G X Y Z f g f' g').
Qed.

Lemma rFa_cont (X Y : CPO) :
is_continuous (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
  (P2 := CONT_DCPO (rF X) (rF Y)) (fun p => rFa X Y (fst p) (snd p)).
Proof.
exact (lact_cont G X Y).
Qed.

Definition ruleT : CPO := lcT rF rFa rFa_id rFa_comp rFa_cont.

Definition rule_fold : CONT (rF ruleT) ruleT :=
lc_fold rF rFa rFa_id rFa_comp rFa_cont.

Definition rule_unfold : CONT ruleT (rF ruleT) :=
lc_unfold rF rFa rFa_id rFa_comp rFa_cont.

Theorem rule_fold_unfold (t : ruleT) : fonc rule_fold (fonc rule_unfold t) = t.
Proof.
exact (lc_fold_unfold rF rFa rFa_id rFa_comp rFa_cont t).
Qed.

Theorem rule_unfold_fold (s : rF ruleT) :
fonc rule_unfold (fonc rule_fold s) = s.
Proof.
exact (lc_unfold_fold rF rFa rFa_id rFa_comp rFa_cont s).
Qed.

Theorem rule_canonicity :
is_least_fixpoint (X := CONT_DCPO ruleT ruleT)
  (lc_delta rF rFa rFa_id rFa_comp rFa_cont) (idC ruleT).
Proof.
exact (lc_canonicity rF rFa rFa_id rFa_comp rFa_cont).
Qed.

End RuleSolution.

(* X = (D + nat * X) lifted, built by the rules *)
Section RuleList.

Variable D : DCPO.

Definition ls_fam (b : bool) : LCF :=
if b then lconst D else lprod (lconst NatD) lvar.

Definition listR : PLCF := plift (lsum bool ls_fam).

Variables X Y : CPO.
Variable f : CONT X Y.
Variable g : CONT Y X.

Lemma listR_bot : fonc (lact listR X Y f g) lbot = lbot.
Proof.
reflexivity.
Qed.

Lemma listR_inl (d : D) :
fonc (lact listR X Y f g) (lift (sg bool (fun b => lob (ls_fam b) X) true d)) =
lift (sg bool (fun b => lob (ls_fam b) Y) true d).
Proof.
reflexivity.
Qed.

Lemma listR_inr (n : nat) (x : X) :
fonc (lact listR X Y f g)
  (lift (sg bool (fun b => lob (ls_fam b) X) false (n, x))) =
lift (sg bool (fun b => lob (ls_fam b) Y) false (n, fonc f x)).
Proof.
reflexivity.
Qed.

End RuleList.

(* X = [X -> X] lifted, built by the rules *)
Section RuleFun.

Definition funR : PLCF := plift (lfun lvar pvar).

Variables X Y : CPO.
Variable f : CONT X Y.
Variable g : CONT Y X.

Lemma funR_bot : fonc (lact funR X Y f g) lbot = lbot.
Proof.
reflexivity.
Qed.

Lemma funR_up (k : CONT X X) :
fonc (lact funR X Y f g) (lift (k : lob (lfun lvar pvar) X)) =
lift (ccomp f (ccomp k g) : lob (lfun lvar pvar) Y).
Proof.
reflexivity.
Qed.

End RuleFun.
