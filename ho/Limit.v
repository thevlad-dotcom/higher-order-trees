From Stdlib Require Import FunctionalExtensionality ProofIrrelevance
 Arith Lia.
From HO Require Export EP.

Unset Implicit Arguments.

(* the limit of a chain of embedding-projection pairs *)
Section Chain.

Variable Dn : nat -> DCPO.
Variable pn : forall n, EP (Dn n) (Dn (S n)).

(* one element at each level, related by the projections *)
Record LIM : Type := {
  th : forall n, Dn n;
  th_coh : forall n, fonc (prj (pn n)) (th (S n)) = th n
}.

Lemma lim_equal (x y : LIM) : (forall n, th x n = th y n) -> x = y.
Proof.
destruct x as [f Hf], y as [g Hg]. cbn. intro H.
assert (E : f = g) by (extensionality n; apply H).
subst g. f_equal. apply proof_irrelevance.
Qed.

Definition lim_Poset : Poset :=
{|
  carrier := LIM;
  ord := fun x y => forall n, th x n <= th y n;
  refl := fun x n => refl (th x n);
  trans := fun x y z H1 H2 n => trans _ _ _ (H1 n) (H2 n);
  antisym := fun x y H1 H2 =>
    lim_equal x y (fun n => antisym _ _ (H1 n) (H2 n))
|}.

(* the element at level n *)
Definition at_level (n : nat) (x : lim_Poset) : Dn n := th x n.

Lemma at_mono (n : nat) :
is_monotonic (P1 := lim_Poset) (P2 := Dn n) (at_level n).
Proof.
intros x y H. exact (H n).
Qed.

Lemma at_directed (n : nat) (S : Setof lim_Poset) :
is_directed S -> is_directed (P := Dn n) (fmap S (at_level n)).
Proof.
apply monotonic_directed, at_mono.
Qed.

(* lubs are taken level by level *)
Lemma lub_coh (S : Setof lim_Poset) (Hd : is_directed S) (n : nat) :
fonc (prj (pn n))
  (lub (fmap S (at_level (Datatypes.S n))) (at_directed (Datatypes.S n) S Hd)) =
lub (fmap S (at_level n)) (at_directed n S Hd).
Proof.
set (l := lub (fmap S (at_level (Datatypes.S n)))
  (at_directed (Datatypes.S n) S Hd)).
assert (Hl : is_lub (fmap S (at_level (Datatypes.S n))) l)
  by apply lub_is_lub.
assert (Hp := continuous_implies_commutes_with_lub
  (fonc (prj (pn n))) (cont (prj (pn n))) _ l
  (at_directed (Datatypes.S n) S Hd) Hl).
apply (is_lub_unique (fmap S (at_level n))); [ | apply lub_is_lub].
apply (is_lub_ext (fmap (fmap S (at_level (Datatypes.S n)))
  (fonc (prj (pn n))))); [ | exact Hp].
intro y. split.
- intros (z & (x & Hx & Hz) & Hy). subst.
  exists x. split; [exact Hx | apply th_coh].
- intros (x & Hx & Hy). subst.
  exists (th x (Datatypes.S n)). split.
  + now exists x.
  + symmetry. apply th_coh.
Qed.

Definition lim_lub (S : Setof lim_Poset) (Hd : is_directed S) : lim_Poset :=
{| th := fun n => lub (fmap S (at_level n)) (at_directed n S Hd);
   th_coh := lub_coh S Hd |}.

(* an element that is a lub at each level is a lub *)
Lemma lub_levels (S : Setof lim_Poset) (l : lim_Poset) :
(forall n, is_lub (fmap S (at_level n)) (th l n)) -> is_lub S l.
Proof.
intro H. split.
- intros x Hx n. apply (proj1 (H n)). now exists x.
- intros u Hu n. apply (proj2 (H n)).
  intros y (x & Hx & Hy). subst. exact (Hu x Hx n).
Qed.

Lemma lim_lub_is_lub (S : Setof lim_Poset) (Hd : is_directed S) :
is_lub S (lim_lub S Hd).
Proof.
apply lub_levels. intro n. apply lub_is_lub.
Qed.

Definition lim_DCPO : DCPO :=
{|
  dcpo_poset := lim_Poset;
  lub := lim_lub;
  lub_is_lub := lim_lub_is_lub
|}.

(* a directed lub is a lub at each level *)
Lemma lim_is_lub (S : Setof lim_DCPO) (l : lim_DCPO) (n : nat) :
is_directed S -> is_lub S l ->
is_lub (fmap S (at_level n)) (th l n).
Proof.
intros Hd Hl.
assert (Heq : l = lim_lub S Hd).
{ apply (is_lub_unique S); [exact Hl | apply lim_lub_is_lub]. }
rewrite Heq. cbn. apply lub_is_lub.
Qed.

Lemma at_continuous (n : nat) :
is_continuous (P1 := lim_DCPO) (P2 := Dn n) (at_level n).
Proof.
apply mono_commutes_implies_continuous; [apply at_mono | ].
intros S l Hd Hl. now apply lim_is_lub.
Qed.

Definition atC (n : nat) : CONT lim_DCPO (Dn n) :=
@Build_CONT lim_DCPO (Dn n) (at_level n) (at_continuous n).

(* a function into the limit is continuous if it is so at each level *)
Lemma lim_cont_crit (P : DCPO) (f : P -> lim_DCPO) :
(forall n, is_continuous (P1 := P) (P2 := Dn n) (fun x => th (f x) n)) ->
is_continuous (P1 := P) (P2 := lim_DCPO) f.
Proof.
intro H. apply mono_commutes_implies_continuous.
- intros x y Hxy n.
  exact (continuous_implies_monotonic _ (H n) x y Hxy).
- intros S l Hd Hl. apply lub_levels. intro n.
  assert (Hn := continuous_implies_commutes_with_lub _ (H n) S l Hd Hl).
  apply (is_lub_ext (fmap S (fun x => th (f x) n))); [ | exact Hn].
  intro y. split.
  + intros (x & Hx & Hy). subst.
    exists (f x). split; [now exists x | reflexivity].
  + intros (z & (x & Hx & Hz) & Hy). subst. now exists x.
Qed.

(* from level 0 to level m, by the embeddings *)
Definition up0 (m : nat) : Dn 0 -> Dn m :=
nat_rect (fun m => Dn 0 -> Dn m) (fun x => x)
  (fun m rec x => fonc (emb (pn m)) (rec x)) m.

Lemma up0_continuous (m : nat) :
is_continuous (P1 := Dn 0) (P2 := Dn m) (up0 m).
Proof.
induction m as [ | m IH].
- exact (id_is_continuous (P := Dn 0)).
- exact (comp_is_continuous (P1 := Dn 0) (P2 := Dn m)
    (P3 := Dn (Datatypes.S m)) (fonc (emb (pn m))) (up0 m)
    (cont (emb (pn m))) IH).
Qed.

Definition in0 (x : Dn 0) : lim_DCPO :=
{| th := fun m => up0 m x;
   th_coh := fun m => prj_emb (pn m) (up0 m x) |}.

Lemma in0_continuous :
is_continuous (P1 := Dn 0) (P2 := lim_DCPO) in0.
Proof.
apply lim_cont_crit. exact up0_continuous.
Qed.

Lemma up0_below (t : LIM) (m : nat) : up0 m (th t 0) <= th t m.
Proof.
induction m as [ | m IH].
- apply refl.
- change (fonc (emb (pn m)) (up0 m (th t 0)) <= th t (Datatypes.S m)).
  apply (ep_adjoint _ _ (pn m)). rewrite th_coh. exact IH.
Qed.

(* the pair between level 0 and the limit *)
Definition ep0 : EP (Dn 0) lim_DCPO :=
{| emb := @Build_CONT (Dn 0) lim_DCPO in0 in0_continuous;
   prj := atC 0;
   prj_emb := fun x => eq_refl;
   emb_prj := fun t m => up0_below t m |}.

End Chain.

(* the chain without its first level has the same limit *)
Section Shift.

Variable Dn : nat -> DCPO.
Variable pn : forall n, EP (Dn n) (Dn (S n)).

Local Abbreviation Dn' := (fun k => Dn (S k)).
Local Abbreviation pn' := (fun k => pn (S k)).
Local Abbreviation L := (lim_DCPO Dn pn).
Local Abbreviation L' := (lim_DCPO Dn' pn').

Definition shiftT (t : L) : L' :=
{| th := fun k => th Dn pn t (S k) : Dn' k;
   th_coh := fun k => th_coh Dn pn t (S k) |}.

Definition unshift_th (s : L') (n : nat) : Dn n :=
match n return Dn n with
| 0 => fonc (prj (pn 0)) (th Dn' pn' s 0)
| S k => th Dn' pn' s k
end.

Lemma unshift_coh (s : L') (n : nat) :
fonc (prj (pn n)) (unshift_th s (S n)) = unshift_th s n.
Proof.
destruct n as [ | k]; [reflexivity | ].
exact (th_coh Dn' pn' s k).
Qed.

Definition unshiftT (s : L') : L :=
{| th := unshift_th s; th_coh := unshift_coh s |}.

Lemma shift_unshift (s : L') : shiftT (unshiftT s) = s.
Proof.
now apply (lim_equal Dn' pn').
Qed.

Lemma unshift_shift (t : L) : unshiftT (shiftT t) = t.
Proof.
apply (lim_equal Dn pn). intros [ | k]; [ | reflexivity].
exact (th_coh Dn pn t 0).
Qed.

Lemma shiftT_continuous :
is_continuous (P1 := L) (P2 := L') shiftT.
Proof.
apply (lim_cont_crit Dn' pn'). intro k.
exact (at_continuous Dn pn (S k)).
Qed.

Lemma unshiftT_continuous :
is_continuous (P1 := L') (P2 := L) unshiftT.
Proof.
apply (lim_cont_crit Dn pn). intros [ | k].
- exact (comp_is_continuous (P1 := L') (P2 := Dn 1) (P3 := Dn 0)
    (fonc (prj (pn 0))) (at_level Dn' pn' 0)
    (cont (prj (pn 0))) (at_continuous Dn' pn' 0)).
- exact (at_continuous Dn' pn' k).
Qed.

Definition shift_ep : EP L' L :=
{| emb := @Build_CONT L' L unshiftT unshiftT_continuous;
   prj := @Build_CONT L L' shiftT shiftT_continuous;
   prj_emb := shift_unshift;
   emb_prj := fun t =>
     eq_ind_r (fun u : L => u <= t) (refl t) (unshift_shift t) |}.

End Shift.

(* the pair between level n and the limit *)
Definition ep_lim (Dn : nat -> DCPO)
(pn : forall n, EP (Dn n) (Dn (S n))) (n : nat) :
EP (Dn n) (lim_DCPO Dn pn) :=
nat_rect
  (fun n => forall (Dn : nat -> DCPO) (pn : forall n, EP (Dn n) (Dn (S n))),
     EP (Dn n) (lim_DCPO Dn pn))
  (fun Dn pn => ep0 Dn pn)
  (fun k rec Dn pn =>
     ep_comp (Dn (S k))
       (lim_DCPO (fun k => Dn (S k)) (fun k => pn (S k)))
       (lim_DCPO Dn pn)
       (rec (fun k => Dn (S k)) (fun k => pn (S k)))
       (shift_ep Dn pn))
  n Dn pn.

(* its projection takes the element at level n *)
Lemma prj_ep_lim (Dn : nat -> DCPO)
(pn : forall n, EP (Dn n) (Dn (S n))) (n : nat) (t : lim_DCPO Dn pn) :
fonc (prj (ep_lim Dn pn n)) t = th Dn pn t n.
Proof.
revert Dn pn t. induction n as [ | k IH]; intros Dn pn t.
- reflexivity.
- exact (IH (fun k => Dn (S k)) (fun k => pn (S k)) (shiftT Dn pn t)).
Qed.

Lemma emb_ep_lim_at (Dn : nat -> DCPO)
(pn : forall n, EP (Dn n) (Dn (S n))) (n : nat) (x : Dn n) :
th Dn pn (fonc (emb (ep_lim Dn pn n)) x) n = x.
Proof.
rewrite <- prj_ep_lim. apply prj_emb.
Qed.

(* the pairs to the limit agree with the pairs of the chain *)
Theorem ep_lim_compat (Dn : nat -> DCPO)
(pn : forall n, EP (Dn n) (Dn (S n))) (n : nat) :
ep_comp (Dn n) (Dn (S n)) (lim_DCPO Dn pn) (pn n) (ep_lim Dn pn (S n)) =
ep_lim Dn pn n.
Proof.
apply EP_equal. apply emb_unique.
apply CONT_equal. extensionality t.
change (fonc (prj (pn n)) (fonc (prj (ep_lim Dn pn (S n))) t) =
  fonc (prj (ep_lim Dn pn n)) t).
rewrite !prj_ep_lim. apply th_coh.
Qed.

(* every element of the limit is the lub of its levels *)
Section Approx.

Variable Dn : nat -> DCPO.
Variable pn : forall n, EP (Dn n) (Dn (S n)).

Local Abbreviation DD := (fun n => Dn n : DCPO).
Local Abbreviation L := (lim_DCPO DD pn).
Local Abbreviation en n := (fonc (emb (ep_lim DD pn n))).
Local Abbreviation lv := (th DD pn).

Lemma en_mono (n : nat) (x x' : Dn n) : x <= x' -> en n x <= en n x'.
Proof.
exact (emb_mono (Dn n) L (ep_lim DD pn n) x x').
Qed.

(* the embedding of level n, through level n + 1 *)
Lemma en_step (n : nat) (x : Dn n) :
en n x = en (S n) (fonc (emb (pn n)) x).
Proof.
exact (f_equal (fun p => fonc (emb p) x) (eq_sym (ep_lim_compat DD pn n))).
Qed.

Lemma en_below (n : nat) (t : L) : en n (lv t n) <= t.
Proof.
rewrite <- (prj_ep_lim DD pn n t). apply emb_prj.
Qed.

Lemma en_at (n : nat) (x : Dn n) : lv (en n x) n = x.
Proof.
exact (emb_ep_lim_at DD pn n x).
Qed.

(* the approximations of t from each level *)
Definition approx (t : L) : Setof L := fun z => exists n, z = en n (lv t n).

Lemma approx_step (t : L) (n : nat) :
en n (lv t n) <= en (S n) (lv t (S n)).
Proof.
rewrite en_step. apply en_mono.
rewrite <- (th_coh DD pn t n). apply emb_prj.
Qed.

Lemma approx_le (t : L) (n k : nat) :
Nat.le n k -> en n (lv t n) <= en k (lv t k).
Proof.
induction 1 as [ | k Hle IH].
- apply refl.
- exact (trans _ _ _ IH (approx_step t k)).
Qed.

Lemma approx_directed (t : L) : is_directed (approx t).
Proof.
split.
- apply not_empty_member. exists (en 0 (lv t 0)). now exists 0.
- intros x y (n & Hx) (m & Hy). subst.
  destruct (Nat.le_ge_cases n m) as [H | H].
  + exists (en m (lv t m)). split; [now exists m | ].
    split; [now apply approx_le | apply refl].
  + exists (en n (lv t n)). split; [now exists n | ].
    split; [apply refl | now apply approx_le].
Qed.

(* every element is the lub of its approximations *)
Theorem approx_lub (t : L) : is_lub (approx t) t.
Proof.
split.
- intros z (n & Hz). subst. apply en_below.
- intros u Hu m.
  rewrite <- (en_at m (lv t m)).
  exact (Hu (en m (lv t m)) (ex_intro _ m eq_refl) m).
Qed.

End Approx.

(* the one-point domain *)
Lemma tt_least (x : U) : ord (p := U) tt x.
Proof.
destruct x. apply (refl (p := U)).
Qed.

Definition UP : CPO := {| dcpo_cpo := U; bot := tt; bot_least := tt_least |}.

(* the limit of a chain of CPOs is a CPO *)
Section LimP.

Variable Dn : nat -> CPO.
Variable pn : forall n, EP (Dn n) (Dn (S n)).

Local Abbreviation DD := (fun n => Dn n : DCPO).

Lemma pbot_coh (n : nat) :
fonc (prj (pn n)) (@bot (Dn (S n))) = @bot (Dn n).
Proof.
apply antisym; [ | apply @bot_least].
apply (trans _ (fonc (prj (pn n)) (fonc (emb (pn n)) (@bot (Dn n))))).
- apply (prj_mono _ _ (pn n)). apply @bot_least.
- rewrite prj_emb. apply refl.
Qed.

Definition lim_bot : lim_DCPO DD pn :=
@Build_LIM DD pn (fun n => @bot (Dn n)) pbot_coh.

Lemma lim_bot_least (x : lim_DCPO DD pn) : lim_bot <= x.
Proof.
intro n. apply @bot_least.
Qed.

Definition lim_CPO : CPO :=
{| dcpo_cpo := lim_DCPO DD pn; bot := lim_bot; bot_least := lim_bot_least |}.

End LimP.
