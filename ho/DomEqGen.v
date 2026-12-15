From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export Cone.

Unset Implicit Arguments.

(* the solution of X = F X, for F on CPOs and their pairs *)
Section DomEqGen.

Variable F : CPO -> CPO.
Variable Fep : forall X Y : CPO, EP X Y -> EP (F X) (F Y).

(* F preserves composition *)
Hypothesis Fep_comp : forall (X Y Z : CPO) (p : EP X Y) (q : EP Y Z),
  ep_comp (F X) (F Y) (F Z) (Fep X Y p) (Fep Y Z q) =
  Fep X Z (ep_comp X Y Z p q).

(* F preserves increasing round trips whose lub is the identity *)
Hypothesis Fep_lub : forall (X : CPO) (Y : nat -> CPO) (q : forall n, EP (Y n) X),
  (forall n k x, Nat.le n k ->
     fonc (emb (q n)) (fonc (prj (q n)) x) <=
     fonc (emb (q k)) (fonc (prj (q k)) x)) ->
  (forall x, is_lub (fun y => exists n,
     y = fonc (emb (q n)) (fonc (prj (q n)) x)) x) ->
  forall s : F X, is_lub (fun y => exists n,
     y = fonc (emb (Fep (Y n) X (q n))) (fonc (prj (Fep (Y n) X (q n))) s)) s.

(* the first pair, from the one-point domain *)
Definition gp0 : EP UP (F UP) :=
{| emb := @Build_CONT UP (F UP) (fun _ => @bot (F UP))
     (cst_is_continuous (P1 := UP) (P2 := F UP) (@bot (F UP)));
   prj := @Build_CONT (F UP) UP (fun _ => tt)
     (cst_is_continuous (P1 := F UP) (P2 := UP) tt);
   prj_emb := fun x : unit => match x with tt => eq_refl end;
   emb_prj := fun y => @bot_least (F UP) y |}.

(* the chain obtained by iterating F, by the recursor of nat *)
Definition gDn (n : nat) : CPO :=
nat_rect (fun _ => CPO) UP (fun _ X => F X) n.

Definition gpn (n : nat) : EP (gDn n) (gDn (S n)) :=
nat_rect (fun n => EP (gDn n) (gDn (S n))) gp0
  (fun k pk => Fep (gDn k) (gDn (S k)) pk) n.

Definition gT : CPO := lim_CPO gDn gpn.

Local Abbreviation DD := (fun n => gDn n : DCPO).
Local Abbreviation DD' := (fun k => DD (S k)).
Local Abbreviation pn' := (fun k => gpn (S k)).
Local Abbreviation q n := (ep_lim DD gpn n : EP (gDn n) gT).

(* the pairs from the levels of the chain to F gT *)
Definition grn (n : nat) : EP (DD' n) (F gT) := Fep (gDn n) gT (q n).

Lemma grn_compat (n : nat) :
ep_comp (DD' n) (DD' (S n)) (F gT) (pn' n) (grn (S n)) = grn n.
Proof.
unfold grn.
change (ep_comp (F (gDn n)) (F (gDn (S n))) (F gT)
  (Fep (gDn n) (gDn (S n)) (gpn n)) (Fep (gDn (S n)) gT (q (S n))) =
  Fep (gDn n) gT (q n)).
rewrite Fep_comp. f_equal.
exact (ep_lim_compat DD gpn n).
Qed.

(* the round trips of gT through the levels *)
Lemma gq_le (n k : nat) (x : gT) :
Nat.le n k ->
fonc (emb (q n)) (fonc (prj (q n)) x) <= fonc (emb (q k)) (fonc (prj (q k)) x).
Proof.
intro H.
rewrite !(prj_ep_lim DD gpn).
exact (approx_le DD gpn x n k H).
Qed.

Lemma gq_lub (x : gT) :
is_lub (fun y => exists n, y = fonc (emb (q n)) (fonc (prj (q n)) x)) x.
Proof.
apply (is_lub_ext (approx DD gpn x)); [ | apply approx_lub].
intro y. unfold approx.
split; intros (n & Hn); exists n; rewrite Hn;
  [rewrite (prj_ep_lim DD gpn) | rewrite (prj_ep_lim DD gpn)]; reflexivity.
Qed.

(* every element of F gT is the lub of its round trips *)
Lemma grn_lub (s : F gT) :
is_lub (fun y => exists n,
  y = fonc (emb (grn n)) (fonc (prj (grn n)) s)) s.
Proof.
exact (Fep_lub gT gDn (fun n => q n) gq_le gq_lub s).
Qed.

Local Abbreviation LT' := (lim_DCPO DD' pn').

(* the two halves of the isomorphism *)
Definition gfold (s : F gT) : gT :=
unshiftT DD gpn (down DD' pn' (F gT) grn grn_compat s).

Definition gunfold (t : gT) : F gT :=
up DD' pn' (F gT) grn grn_compat (shiftT DD gpn t).

Lemma gfold_continuous : is_continuous (P1 := F gT) (P2 := gT) gfold.
Proof.
exact (comp_is_continuous (P1 := F gT) (P2 := LT') (P3 := gT)
  (unshiftT DD gpn) (down DD' pn' (F gT) grn grn_compat)
  (unshiftT_continuous DD gpn)
  (down_continuous DD' pn' (F gT) grn grn_compat)).
Qed.

Lemma gunfold_continuous : is_continuous (P1 := gT) (P2 := F gT) gunfold.
Proof.
exact (comp_is_continuous (P1 := gT) (P2 := LT') (P3 := F gT)
  (up DD' pn' (F gT) grn grn_compat) (shiftT DD gpn)
  (up_continuous DD' pn' (F gT) grn grn_compat)
  (shiftT_continuous DD gpn)).
Qed.

Definition gfoldC : CONT (F gT) gT :=
@Build_CONT (F gT) gT gfold gfold_continuous.

Definition gunfoldC : CONT gT (F gT) :=
@Build_CONT gT (F gT) gunfold gunfold_continuous.

(* gT is isomorphic to F gT *)
Theorem gfold_unfold (t : gT) : gfold (gunfold t) = t.
Proof.
unfold gfold, gunfold.
rewrite (down_up DD' pn' (F gT) grn grn_compat).
exact (unshift_shift DD gpn t).
Qed.

Theorem gunfold_fold (s : F gT) : gunfold (gfold s) = s.
Proof.
unfold gfold, gunfold.
rewrite (shift_unshift DD gpn).
exact (up_down DD' pn' (F gT) grn grn_compat grn_lub s).
Qed.

End DomEqGen.
