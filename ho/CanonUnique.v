From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export LimColim.

Unset Implicit Arguments.

(* a domain with the property of the canonical solution is isomorphic to it *)
Section CanonUnique.

Variable F : CPO -> CPO.
Variable Fep : forall X Y : CPO, EP X Y -> EP (F X) (F Y).

Hypothesis Fep_id : forall X : CPO, Fep X X (ep_id X) = ep_id (F X).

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

Local Abbreviation T := (gT F Fep).
Local Abbreviation al := (alpha F Fep Fep_comp Fep_lub).

(* a pair from X to Y commutes with b and c *)
Definition comm_pair (X Y : CPO) (b : EP (F X) X) (c : EP (F Y) Y)
(j : EP X Y) : Prop :=
ep_comp (F X) X Y b j = ep_comp (F X) (F Y) Y (Fep X Y j) c.

Lemma comm_pair_id (X : CPO) (b : EP (F X) X) : comm_pair X X b b (ep_id X).
Proof.
unfold comm_pair. rewrite Fep_id.
rewrite (ep_comp_id_r (F X) X b). symmetry. exact (ep_comp_id_l (F X) X b).
Qed.

Lemma comm_pair_comp (X Y Z : CPO) (b : EP (F X) X) (c : EP (F Y) Y)
(d : EP (F Z) Z) (i : EP X Y) (j : EP Y Z) :
comm_pair X Y b c i -> comm_pair Y Z c d j ->
comm_pair X Z b d (ep_comp X Y Z i j).
Proof.
unfold comm_pair. intros Hi Hj.
rewrite <- (ep_comp_assoc (F X) X Y Z b i j). rewrite Hi.
rewrite (ep_comp_assoc (F X) (F Y) Y Z (Fep X Y i) c j). rewrite Hj.
rewrite <- (ep_comp_assoc (F X) (F Y) (F Z) Z (Fep X Y i) (Fep Y Z j) d).
rewrite Fep_comp. reflexivity.
Qed.

Variable X : CPO.
Variable beta : EP (F X) X.

(* X has the property of the canonical solution *)
Hypothesis X_canon : forall (Y : CPO) (c : EP (F Y) Y),
  exists j : EP X Y, comm_pair X Y beta c j /\
    forall j' : EP X Y, comm_pair X Y beta c j' -> j' = j.

Theorem canonical_unique :
exists i : EP T X, comm_pair T X al beta i /\
  forall x : X, fonc (emb i) (fonc (prj i) x) = x.
Proof.
destruct (dom_eq_canonical F Fep Fep_comp Fep_lub X beta) as (Hi & _).
set (i := iota F Fep Fep_comp X beta) in *.
destruct (X_canon T al) as (j & Hj & _).
assert (HB : ep_comp X T X j i = ep_id X).
{ destruct (X_canon X beta) as (k & _ & Hu).
  rewrite (Hu (ep_comp X T X j i)
    (comm_pair_comp X T X beta al beta j i Hj Hi)).
  symmetry. exact (Hu (ep_id X) (comm_pair_id X beta)). }
exists i. split; [exact Hi | ].
intro x.
assert (Hx : fonc (emb i) (fonc (emb j) x) = x)
  by exact (f_equal (fun p => fonc (emb p) x) HB).
assert (Hp : fonc (prj i) x = fonc (emb j) x).
{ rewrite <- Hx at 1. apply prj_emb. }
rewrite Hp. exact Hx.
Qed.

End CanonUnique.
