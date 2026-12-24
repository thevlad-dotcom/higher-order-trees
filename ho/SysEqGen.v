(* The solution of a system of domain equations X i = F X i. *)
From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export SysAdm DomEqCanon.

Unset Implicit Arguments.

Section SysEqGen.

(* the indices of the unknowns *)
Variable I : Type.

(* one CPO for every index, from a family of CPOs *)
Variable F : (I -> CPO) -> I -> CPO.
Variable Fep : forall X Y : I -> CPO, FEP I X Y -> FEP I (F X) (F Y).

(* F preserves identities and composition *)
Hypothesis Fep_id : forall (X : I -> CPO) (i : I),
  Fep X X (fep_id I X) i = ep_id (F X i).

Hypothesis Fep_comp : forall (X Y Z : I -> CPO) (p : FEP I X Y)
  (q : FEP I Y Z) (i : I),
  ep_comp (F X i) (F Y i) (F Z i) (Fep X Y p i) (Fep Y Z q i) =
  Fep X Z (fep_comp I X Y Z p q) i.

(* F preserves increasing round trips whose lub is the identity *)
Hypothesis Fep_lub : forall (X : I -> CPO) (Y : nat -> I -> CPO)
  (q : forall n, FEP I (Y n) X), incr I X Y q -> tends I X Y q ->
  forall (i : I) (s : F X i), is_lub (fun y => exists n,
     y = fonc (emb (Fep (Y n) X (q n) i))
           (fonc (prj (Fep (Y n) X (q n) i)) s)) s.

(* the family of one-point domains *)
Definition sU : I -> CPO := fun _ => UP.

(* the first pairs, from the one-point domains *)
Definition sp0 : FEP I sU (F sU) := fun i =>
{| emb := @Build_CONT UP (F sU i) (fun _ => @bot (F sU i))
     (cst_is_continuous (P1 := UP) (P2 := F sU i) (@bot (F sU i)));
   prj := @Build_CONT (F sU i) UP (fun _ => tt)
     (cst_is_continuous (P1 := F sU i) (P2 := UP) tt);
   prj_emb := fun x : unit => match x with tt => eq_refl end;
   emb_prj := fun y => @bot_least (F sU i) y |}.

(* the chain of families obtained by iterating F *)
Definition sDn (n : nat) : I -> CPO :=
nat_rect (fun _ => I -> CPO) sU (fun _ X => F X) n.

Definition spn (n : nat) : FEP I (sDn n) (sDn (S n)) :=
nat_rect (fun n => FEP I (sDn n) (sDn (S n))) sp0
  (fun k pk => Fep (sDn k) (sDn (S k)) pk) n.

(* the solution: one limit for every index *)
Definition sT (i : I) : CPO :=
lim_CPO (fun n => sDn n i) (fun n => spn n i).

Local Abbreviation DD i := (fun n => sDn n i : DCPO).
Local Abbreviation pp i := (fun n => spn n i).
Local Abbreviation DD' i := (fun k => DD i (S k)).
Local Abbreviation pp' i := (fun k => spn (S k) i).

(* the pairs from the levels of the chain to the solution *)
Definition sq (n : nat) : FEP I (sDn n) sT :=
fun i => ep_lim (DD i) (pp i) n.

Lemma sq_compat (n : nat) :
fep_comp I (sDn n) (sDn (S n)) sT (spn n) (sq (S n)) = sq n.
Proof.
extensionality i. exact (ep_lim_compat (DD i) (pp i) n).
Qed.

(* the pairs from the levels of the chain to F sT *)
Definition srn (n : nat) : FEP I (sDn (S n)) (F sT) :=
Fep (sDn n) sT (sq n).

Lemma srn_compat (i : I) (n : nat) :
ep_comp (DD' i n) (DD' i (S n)) (F sT i) (pp' i n) (srn (S n) i) = srn n i.
Proof.
unfold srn.
change (ep_comp (F (sDn n) i) (F (sDn (S n)) i) (F sT i)
  (Fep (sDn n) (sDn (S n)) (spn n) i) (Fep (sDn (S n)) sT (sq (S n)) i) =
  Fep (sDn n) sT (sq n) i).
rewrite Fep_comp. now rewrite sq_compat.
Qed.

(* the round trips of the solution through the levels *)
Lemma sq_incr : incr I sT sDn sq.
Proof.
intros i n k x H. unfold sq.
rewrite !(prj_ep_lim (DD i) (pp i)).
exact (approx_le (DD i) (pp i) x n k H).
Qed.

Lemma sq_tends : tends I sT sDn sq.
Proof.
intros i x.
apply (is_lub_ext (approx (DD i) (pp i) x)); [ | apply approx_lub].
intro y. unfold approx, sq.
split; intros (n & Hn); exists n; rewrite Hn;
  [rewrite (prj_ep_lim (DD i) (pp i)) | rewrite (prj_ep_lim (DD i) (pp i))];
  reflexivity.
Qed.

(* every element of F sT i is the lub of its round trips *)
Lemma srn_lub (i : I) (s : F sT i) :
is_lub (fun y => exists n,
  y = fonc (emb (srn n i)) (fonc (prj (srn n i)) s)) s.
Proof.
exact (Fep_lub sT sDn sq sq_incr sq_tends i s).
Qed.

Local Abbreviation rr i := (fun n => srn n i).
Local Abbreviation LT' i := (lim_DCPO (DD' i) (pp' i)).

(* the two halves of the isomorphism, at every index *)
Definition sfold (i : I) (s : F sT i) : sT i :=
unshiftT (DD i) (pp i) (down (DD' i) (pp' i) (F sT i) (rr i) (srn_compat i) s).

Definition sunfold (i : I) (t : sT i) : F sT i :=
up (DD' i) (pp' i) (F sT i) (rr i) (srn_compat i) (shiftT (DD i) (pp i) t).

Lemma sfold_continuous (i : I) :
is_continuous (P1 := F sT i) (P2 := sT i) (sfold i).
Proof.
exact (comp_is_continuous (P1 := F sT i) (P2 := LT' i) (P3 := sT i)
  (unshiftT (DD i) (pp i)) (down (DD' i) (pp' i) (F sT i) (rr i) (srn_compat i))
  (unshiftT_continuous (DD i) (pp i))
  (down_continuous (DD' i) (pp' i) (F sT i) (rr i) (srn_compat i))).
Qed.

Lemma sunfold_continuous (i : I) :
is_continuous (P1 := sT i) (P2 := F sT i) (sunfold i).
Proof.
exact (comp_is_continuous (P1 := sT i) (P2 := LT' i) (P3 := F sT i)
  (up (DD' i) (pp' i) (F sT i) (rr i) (srn_compat i)) (shiftT (DD i) (pp i))
  (up_continuous (DD' i) (pp' i) (F sT i) (rr i) (srn_compat i))
  (shiftT_continuous (DD i) (pp i))).
Qed.

Definition sfoldC (i : I) : CONT (F sT i) (sT i) :=
@Build_CONT (F sT i) (sT i) (sfold i) (sfold_continuous i).

Definition sunfoldC (i : I) : CONT (sT i) (F sT i) :=
@Build_CONT (sT i) (F sT i) (sunfold i) (sunfold_continuous i).

(* sT i is isomorphic to F sT i, for every index i *)
Theorem sfold_unfold (i : I) (t : sT i) : sfold i (sunfold i t) = t.
Proof.
unfold sfold, sunfold.
rewrite (down_up (DD' i) (pp' i) (F sT i) (rr i) (srn_compat i)).
exact (unshift_shift (DD i) (pp i) t).
Qed.

Theorem sunfold_fold (i : I) (s : F sT i) : sunfold i (sfold i s) = s.
Proof.
unfold sfold, sunfold.
rewrite (shift_unshift (DD i) (pp i)).
exact (up_down (DD' i) (pp' i) (F sT i) (rr i) (srn_compat i) (srn_lub i) s).
Qed.

(* the isomorphism, as a pair *)
Definition salpha (i : I) : EP (F sT i) (sT i) :=
{| emb := sfoldC i;
   prj := sunfoldC i;
   prj_emb := sunfold_fold i;
   emb_prj := fun t => eq_ind_r (fun u : sT i => u <= t) (refl t)
     (sfold_unfold i t) |}.

(* salpha after the image of level n is level n+1 *)
Lemma salpha_level (n : nat) (i : I) :
ep_comp (F (sDn n) i) (F sT i) (sT i) (srn n i) (salpha i) = sq (S n) i.
Proof.
apply EP_equal. apply CONT_equal. extensionality y.
change (sfold i (fonc (emb (srn n i)) y) = fonc (emb (sq (S n) i)) y).
unfold sfold.
rewrite (down_inj (DD' i) (pp' i) (F sT i) (rr i) (srn_compat i)).
reflexivity.
Qed.

(* the round trip through level 0 is the least function *)
Lemma sq0_least (i : I) (x y : sT i) :
fonc (emb (sq 0 i)) (fonc (prj (sq 0 i)) x) <= y.
Proof.
apply (emb_least (DD i 0) (sT i) (sq 0 i)).
intro z. destruct z, (fonc (prj (sq 0 i)) x). apply refl.
Qed.

(* the action of F on families of continuous functions *)
Variable Fact : forall X : I -> CPO, FEND I X -> FEND I (F X).

Hypothesis Fact_mono : forall (X : I -> CPO) (h h' : FEND I X),
  (forall i x, fonc (h i) x <= fonc (h' i) x) ->
  forall i u, fonc (Fact X h i) u <= fonc (Fact X h' i) u.

Hypothesis Fact_round : forall (X Y : I -> CPO) (q : FEP I Y X) (i : I),
  Fact X (fround I X Y q) i = ccomp (emb (Fep Y X q i)) (prj (Fep Y X q i)).

(* delta h = fold after F h after unfold, at every index *)
Definition sdelta (h : FEND I sT) : FEND I sT :=
fun i => ccomp (sfoldC i) (ccomp (Fact sT h i) (sunfoldC i)).

Lemma sdelta_mono (h h' : FEND I sT) :
(forall i x, fonc (h i) x <= fonc (h' i) x) ->
forall i x, fonc (sdelta h i) x <= fonc (sdelta h' i) x.
Proof.
intros H i x.
change (sfold i (fonc (Fact sT h i) (sunfold i x)) <=
  sfold i (fonc (Fact sT h' i) (sunfold i x))).
apply (continuous_implies_monotonic _ (sfold_continuous i)).
apply Fact_mono. exact H.
Qed.

(* delta maps the round trip of level n to that of level n+1 *)
Lemma sdelta_round (n : nat) :
sdelta (fround I sT (sDn n) (sq n)) = fround I sT (sDn (S n)) (sq (S n)).
Proof.
extensionality i. unfold sdelta, fround.
change (ccomp (sfoldC i) (ccomp (Fact sT (fround I sT (sDn n) (sq n)) i)
  (sunfoldC i)) = ccomp (emb (sq (S n) i)) (prj (sq (S n) i))).
rewrite Fact_round. rewrite <- salpha_level.
now apply CONT_equal.
Qed.

(* delta maps the identities to the identities *)
Theorem sdelta_id : sdelta (fend_id I sT) = fend_id I sT.
Proof.
extensionality i. unfold sdelta.
assert (E : fend_id I sT = fround I sT sT (fep_id I sT)).
{ extensionality j. now apply CONT_equal. }
rewrite E, Fact_round, Fep_id.
apply CONT_equal. extensionality t.
exact (sfold_unfold i t).
Qed.

(* id is below h if, at every index, h is above delta h or above id *)
Theorem sys_least (h : FEND I sT) :
(forall i, (forall x, fonc (sdelta h i) x <= fonc (h i) x) \/
           (forall x, x <= fonc (h i) x)) ->
forall i x, x <= fonc (h i) x.
Proof.
intro H.
assert (L : forall n i x,
  fonc (emb (sq n i)) (fonc (prj (sq n i)) x) <= fonc (h i) x).
{ induction n as [ | n IH]; intros i x.
  - apply sq0_least.
  - destruct (H i) as [Hd | Hi].
    + apply (trans _ (fonc (sdelta h i) x)); [ | apply Hd].
      change (fonc (fround I sT (sDn (S n)) (sq (S n)) i) x <=
        fonc (sdelta h i) x).
      rewrite <- sdelta_round. apply sdelta_mono. exact IH.
    + apply (trans _ x); [apply emb_prj | apply Hi]. }
intros i x. apply (proj2 (sq_tends i x)).
intros y (n & Hy). subst y. apply L.
Qed.

(* canonicity: the identities are the least fixed point of delta *)
Theorem sys_canonical :
sdelta (fend_id I sT) = fend_id I sT /\
forall h : FEND I sT,
  (forall i x, fonc (sdelta h i) x <= fonc (h i) x) ->
  forall i x, x <= fonc (h i) x.
Proof.
split; [exact sdelta_id | ].
intros h H. apply sys_least. intro i. left. exact (H i).
Qed.

(* canonicity at one index, the other functions being identities *)
Theorem sys_canonical_at (e : I) (h : FEND I sT) :
(forall j, j = e \/ h j = idC (sT j)) ->
(forall x, fonc (sdelta h e) x <= fonc (h e) x) ->
forall x, x <= fonc (h e) x.
Proof.
intros Hj He. apply sys_least. intro i.
destruct (Hj i) as [E | E].
- subst i. left. exact He.
- right. intro x. rewrite E. apply refl.
Qed.

(* the iterates of delta from the least functions *)
Definition sbot : FEND I sT := fun i =>
@Build_CONT (sT i) (sT i) (fun _ => @bot (sT i))
  (cst_is_continuous (P1 := sT i) (P2 := sT i) (@bot (sT i))).

Definition siter (n : nat) : FEND I sT :=
nat_rect (fun _ => FEND I sT) sbot (fun _ h => sdelta h) n.

(* the n-th iterate is the round trip through level n *)
Lemma siter_round (n : nat) : siter n = fround I sT (sDn n) (sq n).
Proof.
induction n as [ | n IH].
- extensionality i. apply CONT_equal. extensionality x.
  apply antisym; [apply (@bot_least (sT i)) | apply sq0_least].
- change (sdelta (siter n) = fround I sT (sDn (S n)) (sq (S n))).
  rewrite IH. apply sdelta_round.
Qed.

(* every element is the lub of its images by the iterates *)
Theorem siter_lub (i : I) (x : sT i) :
is_lub (fun y => exists n, y = fonc (siter n i) x) x.
Proof.
apply (is_lub_ext (fun y => exists n,
  y = fonc (emb (sq n i)) (fonc (prj (sq n i)) x))); [ | apply sq_tends].
intro y. split; intros (n & Hn); exists n; rewrite Hn;
  [rewrite siter_round | rewrite siter_round]; reflexivity.
Qed.

End SysEqGen.
