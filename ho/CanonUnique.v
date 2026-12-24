From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export LimColim.

Unset Implicit Arguments.

(* a solution whose identity is the least fixed point of its delta is T *)
Section CanonUnique.

Variable F : CPO -> CPO.
Variable Fep : forall X Y : CPO, EP X Y -> EP (F X) (F Y).

Hypothesis Fep_comp : forall (X Y Z : CPO) (p : EP X Y) (q : EP Y Z),
  ep_comp (F X) (F Y) (F Z) (Fep X Y p) (Fep Y Z q) =
  Fep X Z (ep_comp X Y Z p q).

Hypothesis Fep_lub : forall (X : CPO) (Y : nat -> CPO) (q : forall n, EP (Y n) X),
  (forall n k x, Nat.le n k ->
     fonc (emb (q n)) (fonc (prj (q n)) x) <=
     fonc (emb (q k)) (fonc (prj (q k)) x)) ->
  (forall x, is_lub (fun y => exists n,
     y = fonc (emb (q n)) (fonc (prj (q n)) x)) x) ->
  forall s : F X, is_lub (fun y => exists n,
     y = fonc (emb (Fep (Y n) X (q n))) (fonc (prj (Fep (Y n) X (q n))) s)) s.

Variable Fd : forall X : CPO, CONT X X -> CONT (F X) (F X).

Hypothesis Fd_round : forall (X Y : CPO) (q : EP Y X),
  Fd X (ccomp (emb q) (prj q)) = ccomp (emb (Fep Y X q)) (prj (Fep Y X q)).

Local Abbreviation T := (gT F Fep).
Local Abbreviation al := (alpha F Fep Fep_comp Fep_lub).

(* another solution, or more generally a pair from F X to X *)
Variable X : CPO.
Variable beta : EP (F X) X.

(* unfold with beta, h on the components, fold with beta *)
Definition deltaX (h : CONT X X) : CONT X X :=
ccomp (emb beta) (ccomp (Fd X h) (prj beta)).

Hypothesis X_canon : is_least_fixpoint (X := CONT_DCPO X X) deltaX (idC X).

Local Abbreviation i := (iota F Fep Fep_comp X beta).

(* the round trip of X through T is a fixed point of deltaX *)
Lemma deltaX_round : deltaX (ccomp (emb i) (prj i)) = ccomp (emb i) (prj i).
Proof.
unfold deltaX. rewrite (Fd_round X T i).
assert (Hi := iota_alg F Fep Fep_comp Fep_lub X beta).
apply CONT_equal. extensionality x.
change (fonc (emb (ep_comp (F T) (F X) X (Fep T X i) beta))
    (fonc (prj (ep_comp (F T) (F X) X (Fep T X i) beta)) x) =
  fonc (emb i) (fonc (prj i) x)).
unfold alg_pair in Hi. rewrite <- Hi.
change (fonc (emb i) (gfold F Fep Fep_comp (gunfold F Fep Fep_comp
  (fonc (prj i) x))) = fonc (emb i) (fonc (prj i) x)).
now rewrite (gfold_unfold F Fep Fep_comp).
Qed.

(* the pair from T to X commutes with alpha and beta and is a bijection *)
Theorem canonical_unique :
exists j : EP T X, alg_pair F Fep Fep_comp Fep_lub X beta j /\
  forall x : X, fonc (emb j) (fonc (prj j) x) = x.
Proof.
exists i. split; [exact (iota_alg F Fep Fep_comp Fep_lub X beta) | ].
intro x. apply antisym; [apply emb_prj | ].
exact (proj2 X_canon (ccomp (emb i) (prj i)) deltaX_round x).
Qed.

End CanonUnique.
