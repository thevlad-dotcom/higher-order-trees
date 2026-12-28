From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export CanonUnique.

Unset Implicit Arguments.

(* locally continuous functors of one unknown, acting on pairs of functions *)
Section LocalCont.

Variable F : CPO -> CPO.
Variable Fa : forall X Y : CPO, CONT X Y -> CONT Y X -> CONT (F X) (F Y).

Hypothesis Fa_id : forall X : CPO, Fa X X (idC X) (idC X) = idC (F X).

Hypothesis Fa_comp : forall (X Y Z : CPO) (f : CONT X Y) (g : CONT Y X)
  (f' : CONT Y Z) (g' : CONT Z Y),
  Fa X Z (ccomp f' f) (ccomp g g') = ccomp (Fa Y Z f' g') (Fa X Y f g).

Hypothesis Fa_cont : forall X Y : CPO,
  is_continuous (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
    (P2 := CONT_DCPO (F X) (F Y)) (fun p => Fa X Y (fst p) (snd p)).

Lemma Fa_mono (X Y : CPO) (f f' : CONT X Y) (g g' : CONT Y X) :
(forall x, fonc f x <= fonc f' x) -> (forall y, fonc g y <= fonc g' y) ->
forall u, fonc (Fa X Y f g) u <= fonc (Fa X Y f' g') u.
Proof.
intros H H' u.
exact (continuous_implies_monotonic
  (P1 := PROD_DCPO (CONT_DCPO X Y) (CONT_DCPO Y X))
  (P2 := CONT_DCPO (F X) (F Y)) (fun p => Fa X Y (fst p) (snd p))
  (Fa_cont X Y) (f, g) (f', g') (conj H H') u).
Qed.

(* the action on one endofunction, used twice *)
Definition Fd (X : CPO) (h : CONT X X) : CONT (F X) (F X) := Fa X X h h.

Lemma Fd_cont (X : CPO) :
is_continuous (P1 := CONT_DCPO X X) (P2 := CONT_DCPO (F X) (F X)) (Fd X).
Proof.
apply (comp_is_continuous (P1 := CONT_DCPO X X)
  (P2 := PROD_DCPO (CONT_DCPO X X) (CONT_DCPO X X))
  (P3 := CONT_DCPO (F X) (F X)) (fun p => Fa X X (fst p) (snd p))
  (fun h => (h, h)) (Fa_cont X X)).
apply (pairing_is_continuous (CONT_DCPO X X) (CONT_DCPO X X) (CONT_DCPO X X));
  exact (id_is_continuous (P := CONT_DCPO X X)).
Qed.

(* a pair is mapped to a pair *)
Lemma lc_prj_emb (X Y : CPO) (p : EP X Y) (u : F X) :
fonc (Fa Y X (prj p) (emb p)) (fonc (Fa X Y (emb p) (prj p)) u) = u.
Proof.
change (fonc (ccomp (Fa Y X (prj p) (emb p)) (Fa X Y (emb p) (prj p))) u = u).
rewrite <- Fa_comp.
replace (ccomp (prj p) (emb p)) with (idC X).
- now rewrite Fa_id.
- apply CONT_equal. extensionality x. symmetry. exact (prj_emb p x).
Qed.

Lemma lc_emb_prj (X Y : CPO) (p : EP X Y) (v : F Y) :
fonc (Fa X Y (emb p) (prj p)) (fonc (Fa Y X (prj p) (emb p)) v) <= v.
Proof.
change (fonc (ccomp (Fa X Y (emb p) (prj p)) (Fa Y X (prj p) (emb p))) v <= v).
rewrite <- Fa_comp.
change (fonc (Fa Y Y (ccomp (emb p) (prj p)) (ccomp (emb p) (prj p))) v <=
  fonc (idC (F Y)) v).
rewrite <- Fa_id.
apply Fa_mono; intro y; exact (emb_prj p y).
Qed.

Definition lc_ep (X Y : CPO) (p : EP X Y) : EP (F X) (F Y) :=
{| emb := Fa X Y (emb p) (prj p); prj := Fa Y X (prj p) (emb p);
   prj_emb := lc_prj_emb X Y p; emb_prj := lc_emb_prj X Y p |}.

Lemma lc_ep_comp (X Y Z : CPO) (p : EP X Y) (q : EP Y Z) :
ep_comp (F X) (F Y) (F Z) (lc_ep X Y p) (lc_ep Y Z q) =
lc_ep X Z (ep_comp X Y Z p q).
Proof.
apply EP_equal; cbn; symmetry; apply Fa_comp.
Qed.

(* round trips whose lub is the identity are mapped to such round trips *)
Section Rounds.

Variable X : CPO.
Variable Y : nat -> CPO.
Variable q : forall n, EP (Y n) X.

Hypothesis q_le : forall n k x, Nat.le n k ->
  fonc (emb (q n)) (fonc (prj (q n)) x) <=
  fonc (emb (q k)) (fonc (prj (q k)) x).

Hypothesis q_lub : forall x, is_lub (fun y => exists n,
  y = fonc (emb (q n)) (fonc (prj (q n)) x)) x.

Definition rt (n : nat) : CONT X X := ccomp (emb (q n)) (prj (q n)).

Definition rts : Setof (CONT X X) := fun h => exists n, h = rt n.

Lemma rts_directed : is_directed (P := CONT_Poset X X) rts.
Proof.
split.
- apply not_empty_member. exists (rt 0). now exists 0.
- intros h h' (n & Hn) (k & Hk). subst.
  exists (rt (Nat.max n k)). split; [now exists (Nat.max n k) | ].
  split; intro x; apply q_le; lia.
Qed.

Lemma rts_lub : lub (d := CONT_DCPO X X) rts rts_directed = idC X.
Proof.
symmetry. apply (is_lub_lub_eq1 (D := CONT_DCPO X X)).
split.
- intros h (n & Hn) x. subst. exact (emb_prj (q n) x).
- intros h Hu x.
  apply (proj2 (q_lub x)). intros y (n & Hn). subst.
  exact (Hu (rt n) (ex_intro _ n eq_refl) x).
Qed.

Lemma lc_ep_lub (s : F X) :
is_lub (fun y => exists n,
  y = fonc (emb (lc_ep (Y n) X (q n))) (fonc (prj (lc_ep (Y n) X (q n))) s)) s.
Proof.
assert (Hrt : forall n,
  fonc (emb (lc_ep (Y n) X (q n))) (fonc (prj (lc_ep (Y n) X (q n))) s) =
  fonc (Fd X (rt n)) s).
{ intro n. unfold Fd, rt. now rewrite Fa_comp. }
destruct (Fd_cont X rts rts_directed) as [Hd' Heq].
rewrite rts_lub in Heq. unfold Fd at 1 in Heq. rewrite Fa_id in Heq.
split.
- intros y (n & Hn). subst. rewrite Hrt.
  change (fonc (Fd X (rt n)) s <= fonc (idC (F X)) s).
  rewrite Heq.
  refine (lub_is_upper (D := CONT_DCPO (F X) (F X))
    (fmap rts (Fd X)) Hd' (Fd X (rt n)) _ s).
  exists (rt n). split; [now exists n | reflexivity].
- intros y Hu.
  change (fonc (idC (F X)) s <= y).
  rewrite Heq.
  destruct (eval_is_continuous_snd (A := F X) (B := F X) s
    (fmap rts (Fd X)) Hd') as [Hd'' Heq'].
  change (eval (lub (d := CONT_DCPO (F X) (F X))
    (fmap rts (Fd X)) Hd', s) <= y).
  refine (eq_ind _ (fun z : F X => z <= y) _ _ (eq_sym Heq')).
  apply lub_is_minimal. intros z (g & (h & (n & Hn) & Hg) & Hz). subst.
  apply Hu. exists n. now rewrite Hrt.
Qed.

End Rounds.

(* the limit of F, a solution of X = F X *)
Definition lcT : CPO := gT F lc_ep.

Definition lc_fold : CONT (F lcT) lcT := gfoldC F lc_ep lc_ep_comp.

Definition lc_unfold : CONT lcT (F lcT) := gunfoldC F lc_ep lc_ep_comp.

Theorem lc_fold_unfold (t : lcT) : fonc lc_fold (fonc lc_unfold t) = t.
Proof.
exact (gfold_unfold F lc_ep lc_ep_comp t).
Qed.

Theorem lc_unfold_fold (s : F lcT) : fonc lc_unfold (fonc lc_fold s) = s.
Proof.
exact (gunfold_fold F lc_ep lc_ep_comp lc_ep_lub s).
Qed.

(* the action on endofunctions maps a round trip to a round trip *)
Lemma lc_round (X Y : CPO) (q : EP Y X) :
Fd X (ccomp (emb q) (prj q)) =
ccomp (emb (lc_ep Y X q)) (prj (lc_ep Y X q)).
Proof.
apply Fa_comp.
Qed.

(* unfold, F (h, h), fold *)
Definition lc_delta (h : CONT lcT lcT) : CONT lcT lcT :=
ccomp lc_fold (ccomp (Fd lcT h) lc_unfold).

(* canonicity: the identity of the limit is the least fixed point of delta *)
Theorem lc_canonicity :
is_least_fixpoint (X := CONT_DCPO lcT lcT) lc_delta (idC lcT).
Proof.
exact (canonicity F lc_ep lc_ep_comp lc_ep_lub Fd
  Fa_id (fun X h h' H => Fa_mono X X h h' h h' H H) lc_round).
Qed.

End LocalCont.
