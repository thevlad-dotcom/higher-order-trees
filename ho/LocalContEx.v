From Stdlib Require Import FunctionalExtensionality.
From HO Require Export LocalCont DomEqExamples SysAdm.

Unset Implicit Arguments.

(* F X = (D + nat * X) lifted is a locally continuous functor; g is not used *)
Section ListLocalCont.

Variable D : DCPO.

Local Abbreviation F := (pob (GList D)).
Local Abbreviation SF X :=
  (sum_fam (const_adm D) (prod_adm (const_adm NatD) par_adm) X).

(* the action on the two summands *)
Definition lsum (X Y : CPO) (f : CONT X Y) (b : bool) :
CONT (SF X b) (SF Y b) :=
match b return CONT (SF X b) (SF Y b) with
| true => idC D
| false => pmapC NatD NatD X Y (idC NatD) f
end.

(* bot to bot, up (inl d) to itself, up (inr (n, x)) to up (inr (n, f x)) *)
Definition lact (X Y : CPO) (f : CONT X Y) : CONT (F X) (F Y) :=
lmap (SG_DCPO bool (SF X)) (SG_DCPO bool (SF Y))
  (sgmap bool (SF X) (SF Y) (lsum X Y f)).

Lemma lact_id (X : CPO) : lact X X (idC X) = idC (F X).
Proof.
apply CONT_equal. extensionality z.
destruct z as [([ | ] & x) | ]; try reflexivity.
now destruct x.
Qed.

Lemma lact_comp (X Y Z : CPO) (f : CONT X Y) (g : CONT Y Z) :
lact X Z (ccomp g f) = ccomp (lact Y Z g) (lact X Y f).
Proof.
apply CONT_equal. extensionality z.
destruct z as [([ | ] & x) | ]; reflexivity.
Qed.

Lemma lact_cont (X Y : CPO) :
is_continuous (P1 := CONT_DCPO X Y) (P2 := CONT_DCPO (F X) (F Y)) (lact X Y).
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO X Y) (B := F X) (C := F Y)).
apply (exp_is_continuous (P := CONT_DCPO X Y) (A := F X) (B := F Y)).
intro z. destruct z as [([ | ] & x) | ].
- exact (cst_is_continuous (P1 := CONT_DCPO X Y) (P2 := F Y)
    (lift (sinl (SF Y) x))).
- destruct x as (n & x).
  exact (comp_is_continuous (P1 := CONT_DCPO X Y) (P2 := Y) (P3 := F Y)
    (fun y : Y => lift (sinr (SF Y) (n, y)))
    (fun f : CONT X Y => fonc f x)
    (comp_is_continuous (P1 := Y) (P2 := SG_DCPO bool (SF Y)) (P3 := F Y)
       lift (fun y : Y => sinr (SF Y) (n, y))
       (lift_continuous (SG_DCPO bool (SF Y)))
       (comp_is_continuous (P1 := Y) (P2 := PROD_DCPO NatD Y)
          (P3 := SG_DCPO bool (SF Y)) (sinr (SF Y)) (fun y : Y => (n, y))
          (sinr_is_continuous (SF Y))
          (is_continuous_pair_snd (P1 := Y) (P2 := NatD) n)))
    (eval_at_continuous X Y x)).
- exact (cst_is_continuous (P1 := CONT_DCPO X Y) (P2 := F Y) lbot).
Qed.

Definition lact2 (X Y : CPO) (f : CONT X Y) (g : CONT Y X) :
CONT (F X) (F Y) := lact X Y f.

Lemma lact2_id (X : CPO) : lact2 X X (idC X) (idC X) = idC (F X).
Proof.
exact (lact_id X).
Qed.

Lemma lact2_comp (X Y Z : CPO) (f : CONT X Y) (g : CONT Y X)
  (f' : CONT Y Z) (g' : CONT Z Y) :
lact2 X Z (ccomp f' f) (ccomp g g') = ccomp (lact2 Y Z f' g') (lact2 X Y f g).
Proof.
exact (lact_comp X Y Z f f').
Qed.

Lemma lact2_cont (X Y : CPO) :
is_continuous (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
  (P2 := CONT_DCPO (F X) (F Y)) (fun p => lact2 X Y (fst p) (snd p)).
Proof.
apply (argwise_continuous (A := CONT_DCPO X Y) (B := CONT_DCPO Y X)
  (C := CONT_DCPO (F X) (F Y))).
- intro f. exact (cst_is_continuous (P1 := CONT_DCPO Y X)
    (P2 := CONT_DCPO (F X) (F Y)) (lact X Y f)).
- intro g. exact (lact_cont X Y).
Qed.

(* the limit of F, its isomorphism, and its canonicity *)
Definition listT : CPO := lcT F lact2 lact2_id lact2_comp lact2_cont.

Definition list_fold : CONT (F listT) listT :=
lc_fold F lact2 lact2_id lact2_comp lact2_cont.

Definition list_unfold : CONT listT (F listT) :=
lc_unfold F lact2 lact2_id lact2_comp lact2_cont.

Theorem list_fold_unfold (t : listT) :
fonc list_fold (fonc list_unfold t) = t.
Proof.
exact (lc_fold_unfold F lact2 lact2_id lact2_comp lact2_cont t).
Qed.

Theorem list_unfold_fold (s : F listT) :
fonc list_unfold (fonc list_fold s) = s.
Proof.
exact (lc_unfold_fold F lact2 lact2_id lact2_comp lact2_cont s).
Qed.

Theorem list_canonicity :
is_least_fixpoint (X := CONT_DCPO listT listT)
  (lc_delta F lact2 lact2_id lact2_comp lact2_cont) (idC listT).
Proof.
exact (lc_canonicity F lact2 lact2_id lact2_comp lact2_cont).
Qed.

End ListLocalCont.

(* F X = [X -> X] lifted is a locally continuous functor; f and g are used *)
Section FunLocalCont.

Definition E (X : CPO) : CPO := LIFT_CPO (CONT_DCPO X X).

(* k to f o k o g *)
Definition cnj (X Y : CPO) (f : CONT X Y) (g : CONT Y X) (k : CONT X X) :
CONT Y Y := ccomp f (ccomp k g).

Lemma cnj_continuous (X Y : CPO) (f : CONT X Y) (g : CONT Y X) :
is_continuous (P1 := CONT_DCPO X X) (P2 := CONT_DCPO Y Y) (cnj X Y f g).
Proof.
exact (comp_is_continuous (P1 := CONT_DCPO X X) (P2 := CONT_DCPO Y X)
  (P3 := CONT_DCPO Y Y) (fun c => ccomp f c) (fun k => ccomp k g)
  (ccomp_continuous_arg Y X Y f) (ccomp_continuous_fst Y X X g)).
Qed.

Definition cnjC (X Y : CPO) (f : CONT X Y) (g : CONT Y X) :
CONT (CONT_DCPO X X) (CONT_DCPO Y Y) :=
@Build_CONT (CONT_DCPO X X) (CONT_DCPO Y Y) (cnj X Y f g)
  (cnj_continuous X Y f g).

(* bot to bot, up k to up (f o k o g) *)
Definition fact (X Y : CPO) (f : CONT X Y) (g : CONT Y X) : CONT (E X) (E Y) :=
lmap (CONT_DCPO X X) (CONT_DCPO Y Y) (cnjC X Y f g).

Lemma fact_id (X : CPO) : fact X X (idC X) (idC X) = idC (E X).
Proof.
apply CONT_equal. extensionality z. destruct z as [k | ]; [ | reflexivity].
apply (f_equal lift). now apply CONT_equal.
Qed.

Lemma fact_comp (X Y Z : CPO) (f : CONT X Y) (g : CONT Y X)
  (f' : CONT Y Z) (g' : CONT Z Y) :
fact X Z (ccomp f' f) (ccomp g g') = ccomp (fact Y Z f' g') (fact X Y f g).
Proof.
apply CONT_equal. extensionality z. destruct z as [k | ]; [ | reflexivity].
apply (f_equal lift). now apply CONT_equal.
Qed.

Lemma fact_cont (X Y : CPO) :
is_continuous (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
  (P2 := CONT_DCPO (E X) (E Y)) (fun p => fact X Y (fst p) (snd p)).
Proof.
apply (argwise_continuous (A := CONT_DCPO X Y) (B := CONT_DCPO Y X)
  (C := CONT_DCPO (E X) (E Y))).
- intro f.
  apply (fonc_enough_for_cont (A := CONT_DCPO Y X) (B := E X) (C := E Y)).
  apply (exp_is_continuous (P := CONT_DCPO Y X) (A := E X) (B := E Y)).
  intro z. destruct z as [k | ].
  + exact (comp_is_continuous (P1 := CONT_DCPO Y X) (P2 := CONT_DCPO Y Y)
      (P3 := E Y) lift (fun g => ccomp f (ccomp k g))
      (lift_continuous (CONT_DCPO Y Y))
      (comp_is_continuous (P1 := CONT_DCPO Y X) (P2 := CONT_DCPO Y X)
         (P3 := CONT_DCPO Y Y) (fun c => ccomp f c) (fun g => ccomp k g)
         (ccomp_continuous_arg Y X Y f) (ccomp_continuous_arg Y X X k))).
  + exact (cst_is_continuous (P1 := CONT_DCPO Y X) (P2 := E Y) lbot).
- intro g.
  apply (fonc_enough_for_cont (A := CONT_DCPO X Y) (B := E X) (C := E Y)).
  apply (exp_is_continuous (P := CONT_DCPO X Y) (A := E X) (B := E Y)).
  intro z. destruct z as [k | ].
  + exact (comp_is_continuous (P1 := CONT_DCPO X Y) (P2 := CONT_DCPO Y Y)
      (P3 := E Y) lift (fun f => ccomp f (ccomp k g))
      (lift_continuous (CONT_DCPO Y Y))
      (ccomp_continuous_fst Y X Y (ccomp k g))).
  + exact (cst_is_continuous (P1 := CONT_DCPO X Y) (P2 := E Y) lbot).
Qed.

(* the limit, a solution of X = [X -> X] lifted, and its canonicity *)
Definition funT : CPO := lcT E fact fact_id fact_comp fact_cont.

Definition fun_fold : CONT (E funT) funT :=
lc_fold E fact fact_id fact_comp fact_cont.

Definition fun_unfold : CONT funT (E funT) :=
lc_unfold E fact fact_id fact_comp fact_cont.

Theorem fun_fold_unfold (t : funT) : fonc fun_fold (fonc fun_unfold t) = t.
Proof.
exact (lc_fold_unfold E fact fact_id fact_comp fact_cont t).
Qed.

Theorem fun_unfold_fold (s : E funT) : fonc fun_unfold (fonc fun_fold s) = s.
Proof.
exact (lc_unfold_fold E fact fact_id fact_comp fact_cont s).
Qed.

Theorem fun_canonicity :
is_least_fixpoint (X := CONT_DCPO funT funT)
  (lc_delta E fact fact_id fact_comp fact_cont) (idC funT).
Proof.
exact (lc_canonicity E fact fact_id fact_comp fact_cont).
Qed.

End FunLocalCont.
