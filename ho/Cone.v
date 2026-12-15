From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export Limit.

Unset Implicit Arguments.

(* a domain with pairs from every level of a chain, and the limit *)
Section Cone.

Variable Dn : nat -> DCPO.
Variable pn : forall n, EP (Dn n) (Dn (S n)).
Variable E : DCPO.
Variable r : forall n, EP (Dn n) E.

(* the pairs into E agree with the pairs of the chain *)
Hypothesis r_compat : forall n,
  ep_comp (Dn n) (Dn (S n)) E (pn n) (r (S n)) = r n.

Local Abbreviation L := (lim_DCPO Dn pn).
Local Abbreviation lv := (th Dn pn).

Lemma r_emb_step (n : nat) (x : Dn n) :
fonc (emb (r n)) x = fonc (emb (r (S n))) (fonc (emb (pn n)) x).
Proof.
exact (f_equal (fun p => fonc (emb p) x) (eq_sym (r_compat n))).
Qed.

Lemma r_prj_step (n : nat) (y : E) :
fonc (prj (r n)) y = fonc (prj (pn n)) (fonc (prj (r (S n))) y).
Proof.
exact (f_equal (fun p => fonc (prj p) y) (eq_sym (r_compat n))).
Qed.

(* from E to the limit: project to every level *)
Definition down (s : E) : L :=
{| th := fun n => fonc (prj (r n)) s;
   th_coh := fun n => eq_sym (r_prj_step n s) |}.

Lemma down_continuous : is_continuous (P1 := E) (P2 := L) down.
Proof.
apply (lim_cont_crit Dn pn). intro n. exact (cont (prj (r n))).
Qed.

(* the images in E of the levels of t *)
Definition cone_set (t : L) : Setof E :=
fun y => exists n, y = fonc (emb (r n)) (lv t n).

Lemma cone_step (t : L) (n : nat) :
fonc (emb (r n)) (lv t n) <= fonc (emb (r (S n))) (lv t (S n)).
Proof.
rewrite r_emb_step. apply (emb_mono _ _ (r (S n))).
rewrite <- (th_coh Dn pn t n). apply emb_prj.
Qed.

Lemma cone_le (t : L) (n k : nat) :
Nat.le n k ->
fonc (emb (r n)) (lv t n) <= fonc (emb (r k)) (lv t k).
Proof.
induction 1 as [ | k Hle IH].
- apply refl.
- exact (trans _ _ _ IH (cone_step t k)).
Qed.

Lemma cone_directed (t : L) : is_directed (cone_set t).
Proof.
split.
- apply not_empty_member. exists (fonc (emb (r 0)) (lv t 0)). now exists 0.
- intros x y (n & Hx) (m & Hy). subst.
  destruct (Nat.le_ge_cases n m) as [H | H].
  + exists (fonc (emb (r m)) (lv t m)). split; [now exists m | ].
    split; [now apply cone_le | apply refl].
  + exists (fonc (emb (r n)) (lv t n)). split; [now exists n | ].
    split; [apply refl | now apply cone_le].
Qed.

(* from the limit to E: the lub of the images of the levels *)
Definition up (t : L) : E := lub (cone_set t) (cone_directed t).

Lemma up_upper (t : L) (n : nat) : fonc (emb (r n)) (lv t n) <= up t.
Proof.
apply (proj1 (lub_is_lub (cone_set t) (cone_directed t))). now exists n.
Qed.

Lemma up_mono : is_monotonic (P1 := L) (P2 := E) up.
Proof.
intros t t' H.
apply (proj2 (lub_is_lub (cone_set t) (cone_directed t))).
intros y (n & Hy). subst.
apply (trans _ (fonc (emb (r n)) (lv t' n))); [ | apply up_upper].
apply (emb_mono _ _ (r n)). exact (H n).
Qed.

Lemma up_continuous : is_continuous (P1 := L) (P2 := E) up.
Proof.
apply mono_commutes_implies_continuous; [exact up_mono | ].
intros S l Hd Hl. split.
- intros y (t & Ht & Hy). subst. apply up_mono. now apply (proj1 Hl).
- intros w Hw.
  apply (proj2 (lub_is_lub (cone_set l) (cone_directed l))).
  intros y (n & Hy). subst.
  assert (Hn := emb_lub _ _ (r n) _ _ (lim_is_lub Dn pn S l n Hd Hl)).
  apply (proj2 Hn).
  intros y (x & (t & Ht & Hx) & Hy). subst.
  apply (trans _ (up t)); [apply up_upper | ].
  apply Hw. now exists t.
Qed.

(* a bound at a level gives a bound at the levels below *)
Lemma prj_below (y : E) (t : L) (m k : nat) :
Nat.le m k -> fonc (prj (r k)) y <= lv t k ->
fonc (prj (r m)) y <= lv t m.
Proof.
induction 1 as [ | k Hle IH]; intro H; [exact H | ].
apply IH. rewrite r_prj_step, <- (th_coh Dn pn t k).
now apply (prj_mono _ _ (pn k)).
Qed.

Theorem down_up (t : L) : down (up t) = t.
Proof.
apply (antisym (p := lim_Poset Dn pn)); intro m.
- change (fonc (prj (r m)) (up t) <= lv t m).
  assert (Hc := continuous_implies_commutes_with_lub _ (cont (prj (r m)))
    (cone_set t) (up t) (cone_directed t)
    (lub_is_lub (cone_set t) (cone_directed t))).
  apply (proj2 Hc).
  intros y (z & (n & Hz) & Hy). subst.
  apply (trans _ (fonc (prj (r m))
    (fonc (emb (r (Nat.max n m))) (lv t (Nat.max n m))))).
  + apply (prj_mono _ _ (r m)). apply cone_le. apply Nat.le_max_l.
  + apply (prj_below _ t m (Nat.max n m) (Nat.le_max_r n m)).
    rewrite prj_emb. apply refl.
- change (lv t m <= fonc (prj (r m)) (up t)).
  rewrite <- (prj_emb (r m) (lv t m)) at 1.
  apply (prj_mono _ _ (r m)). apply up_upper.
Qed.

(* every element of E is the lub of its images through the levels *)
Hypothesis r_lub : forall s : E,
  is_lub (fun y => exists n, y = fonc (emb (r n)) (fonc (prj (r n)) s)) s.

Theorem up_down (s : E) : up (down s) = s.
Proof.
apply (is_lub_unique (cone_set (down s))).
- apply lub_is_lub.
- exact (r_lub s).
Qed.

End Cone.
