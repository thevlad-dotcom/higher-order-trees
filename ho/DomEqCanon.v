From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export DomEqGen.

Unset Implicit Arguments.

(* the pair from the limit to the vertex of a compatible cone *)
Section Mediate.

Variable Dn : nat -> DCPO.
Variable pn : forall n, EP (Dn n) (Dn (S n)).
Variable E : DCPO.
Variable r : forall n, EP (Dn n) E.

Hypothesis r_compat : forall n,
  ep_comp (Dn n) (Dn (S n)) E (pn n) (r (S n)) = r n.

Local Abbreviation L := (lim_DCPO Dn pn).
Local Abbreviation upr := (up Dn pn E r r_compat).
Local Abbreviation downr := (down Dn pn E r r_compat).

Lemma up_down_le (s : E) : upr (downr s) <= s.
Proof.
apply (proj2 (lub_is_lub (cone_set Dn pn E r (downr s))
  (cone_directed Dn pn E r r_compat (downr s)))).
intros y (n & Hy). subst y. apply emb_prj.
Qed.

Definition medE : CONT L E :=
@Build_CONT L E upr (up_continuous Dn pn E r r_compat).

Definition medP : CONT E L :=
@Build_CONT E L downr (down_continuous Dn pn E r r_compat).

Definition med : EP L E :=
{| emb := medE; prj := medP;
   prj_emb := down_up Dn pn E r r_compat;
   emb_prj := up_down_le |}.

(* the mediating pair after the pair of level n is the pair of level n *)
Lemma med_comp (n : nat) : ep_comp (Dn n) L E (ep_lim Dn pn n) med = r n.
Proof.
apply EP_equal. apply emb_unique.
apply CONT_equal. extensionality s.
change (fonc (prj (ep_lim Dn pn n)) (downr s) = fonc (prj (r n)) s).
rewrite prj_ep_lim. reflexivity.
Qed.

Lemma up_inj (n : nat) (x : Dn n) :
upr (fonc (emb (ep_lim Dn pn n)) x) = fonc (emb (r n)) x.
Proof.
exact (f_equal (fun p => fonc (emb p) x) (med_comp n)).
Qed.

Lemma down_inj (n : nat) (x : Dn n) :
downr (fonc (emb (r n)) x) = fonc (emb (ep_lim Dn pn n)) x.
Proof.
rewrite <- up_inj. apply down_up.
Qed.

(* continuous functions that agree on the levels are equal *)
Lemma cone_agree (B : DCPO) (f g : CONT E B) :
(forall s : E, is_lub (fun y => exists n,
   y = fonc (emb (r n)) (fonc (prj (r n)) s)) s) ->
(forall n x, fonc f (fonc (emb (r n)) x) = fonc g (fonc (emb (r n)) x)) ->
f = g.
Proof.
intros Hlub Hag. apply CONT_equal. extensionality s.
assert (Hd := cone_directed Dn pn E r r_compat (downr s)).
assert (Hl : is_lub (cone_set Dn pn E r (downr s)) s) by exact (Hlub s).
apply (is_lub_unique (fmap (cone_set Dn pn E r (downr s)) (fonc f))).
- exact (continuous_implies_commutes_with_lub _ (cont f) _ s Hd Hl).
- apply (is_lub_ext (fmap (cone_set Dn pn E r (downr s)) (fonc g))).
  + intro y. split; intros (z & Hz & Hy); exists z; split; try exact Hz;
      rewrite Hy; destruct Hz as (n & Hz); rewrite Hz;
      [symmetry | ]; apply Hag.
  + exact (continuous_implies_commutes_with_lub _ (cont g) _ s Hd Hl).
Qed.

End Mediate.

(* all pairs from the one-point domain are equal *)
Lemma ep_U_unique (Y : DCPO) (p p' : EP U Y) : p = p'.
Proof.
apply EP_equal. apply CONT_equal. extensionality x. destruct x.
assert (Ht : forall x : U, (tt : U) <= x) by (intros []; apply refl).
apply antisym; apply emb_least; exact Ht.
Qed.

(* a pair from the solution of X = F X to any other solution *)
Section DomEqCanon.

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

Local Abbreviation T := (gT F Fep).
Local Abbreviation DD := (fun n => gDn F n : DCPO).
Local Abbreviation gp := (gpn F Fep).
Local Abbreviation DD' := (fun k => DD (S k)).
Local Abbreviation gp' := (fun k => gp (S k)).
Local Abbreviation q n := (ep_lim DD gp n : EP (gDn F n) T).
Local Abbreviation rn := (grn F Fep).

(* the isomorphism between F T and T, as a pair *)
Definition alpha : EP (F T) T :=
{| emb := gfoldC F Fep Fep_comp;
   prj := gunfoldC F Fep Fep_comp;
   prj_emb := gunfold_fold F Fep Fep_comp Fep_lub;
   emb_prj := fun t => eq_ind_r (fun u : T => u <= t) (refl t)
     (gfold_unfold F Fep Fep_comp t) |}.

(* alpha after the image of level n is level n+1 *)
Lemma alpha_level (n : nat) :
ep_comp (F (gDn F n)) (F T) T (rn n) alpha = q (S n).
Proof.
apply EP_equal. apply CONT_equal. extensionality y.
change (gfold F Fep Fep_comp (fonc (emb (rn n)) y) =
  fonc (emb (q (S n))) y).
unfold gfold.
rewrite (down_inj DD' gp' (F T) rn
  (grn_compat F Fep Fep_comp)).
reflexivity.
Qed.

(* pairs from F T or from T are determined by their levels *)
Lemma pairs_eq_F (B : DCPO) (P P' : EP (F T) B) :
(forall n, ep_comp (F (gDn F n)) (F T) B (rn n) P =
           ep_comp (F (gDn F n)) (F T) B (rn n) P') -> P = P'.
Proof.
intro H. apply EP_equal.
apply (cone_agree DD' gp' (F T) rn
  (grn_compat F Fep Fep_comp) B).
- exact (grn_lub F Fep Fep_lub).
- intros n x. exact (f_equal (fun p => fonc (emb p) x) (H n)).
Qed.

(* another solution, or more generally a pair from F X to X *)
Variable X : CPO.
Variable beta : EP (F X) X.

(* the pairs from the levels of the chain to X *)
Definition ux0 : EP UP X :=
{| emb := @Build_CONT UP X (fun _ => @bot X)
     (cst_is_continuous (P1 := UP) (P2 := X) (@bot X));
   prj := @Build_CONT X UP (fun _ => tt)
     (cst_is_continuous (P1 := X) (P2 := UP) tt);
   prj_emb := fun x : unit => match x with tt => eq_refl end;
   emb_prj := fun y => @bot_least X y |}.

Definition ux (n : nat) : EP (gDn F n) X :=
nat_rect (fun n => EP (gDn F n) X) ux0
  (fun k uk => ep_comp (F (gDn F k)) (F X) X (Fep (gDn F k) X uk) beta) n.

Lemma ux_compat (n : nat) :
ep_comp (gDn F n) (gDn F (S n)) X (gp n) (ux (S n)) = ux n.
Proof.
induction n as [ | k IH].
- apply ep_U_unique.
- change (ep_comp (F (gDn F k)) (F (gDn F (S k))) X
    (Fep (gDn F k) (gDn F (S k)) (gp k))
    (ep_comp (F (gDn F (S k))) (F X) X (Fep (gDn F (S k)) X (ux (S k))) beta) =
    ep_comp (F (gDn F k)) (F X) X (Fep (gDn F k) X (ux k)) beta).
  rewrite <- ep_comp_assoc. rewrite Fep_comp. rewrite IH. reflexivity.
Qed.

(* the mediating pair from T to X *)
Definition iota : EP T X := med DD gp X ux ux_compat.

Lemma iota_level (n : nat) : ep_comp (gDn F n) T X (q n) iota = ux n.
Proof.
exact (med_comp DD gp X ux ux_compat n).
Qed.

(* a pair from T to X commutes with alpha and beta *)
Definition alg_pair (i : EP T X) : Prop :=
ep_comp (F T) T X alpha i = ep_comp (F T) (F X) X (Fep T X i) beta.

Lemma iota_alg : alg_pair iota.
Proof.
unfold alg_pair. apply pairs_eq_F. intro n.
rewrite <- !ep_comp_assoc.
rewrite alpha_level.
transitivity (ux (S n)); [exact (iota_level (S n)) | ].
change (ux (S n) = ep_comp (F (gDn F n)) (F X) X
  (ep_comp (F (gDn F n)) (F T) (F X) (Fep (gDn F n) T (q n)) (Fep T X iota))
  beta).
rewrite Fep_comp. rewrite iota_level. reflexivity.
Qed.

End DomEqCanon.

(* the identity of the solution is the least fixed point of delta *)
Section Canonicity.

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

(* the action of F on continuous endofunctions *)
Variable Fd : forall X : CPO, CONT X X -> CONT (F X) (F X).

Hypothesis Fd_id : forall X : CPO, Fd X (idC X) = idC (F X).

Hypothesis Fd_mono : forall (X : CPO) (h h' : CONT X X),
  (forall x, fonc h x <= fonc h' x) ->
  forall u, fonc (Fd X h) u <= fonc (Fd X h') u.

Hypothesis Fd_round : forall (X Y : CPO) (q : EP Y X),
  Fd X (ccomp (emb q) (prj q)) = ccomp (emb (Fep Y X q)) (prj (Fep Y X q)).

Local Abbreviation T := (gT F Fep).
Local Abbreviation DD := (fun n => gDn F n : DCPO).
Local Abbreviation gp := (gpn F Fep).
Local Abbreviation q n := (ep_lim DD gp n : EP (gDn F n) T).
Local Abbreviation al := (alpha F Fep Fep_comp Fep_lub).

(* unfold, h on the components, fold *)
Definition delta (h : CONT T T) : CONT T T :=
ccomp (gfoldC F Fep Fep_comp) (ccomp (Fd T h) (gunfoldC F Fep Fep_comp)).

Lemma delta_id : delta (idC T) = idC T.
Proof.
unfold delta. rewrite Fd_id.
apply CONT_equal. extensionality t.
exact (gfold_unfold F Fep Fep_comp t).
Qed.

Lemma delta_mono (h h' : CONT T T) :
(forall t, fonc h t <= fonc h' t) ->
forall t, fonc (delta h) t <= fonc (delta h') t.
Proof.
intros H t.
change (fonc (gfoldC F Fep Fep_comp)
    (fonc (Fd T h) (fonc (gunfoldC F Fep Fep_comp) t)) <=
  fonc (gfoldC F Fep Fep_comp)
    (fonc (Fd T h') (fonc (gunfoldC F Fep Fep_comp) t))).
apply (continuous_implies_monotonic _ (cont (gfoldC F Fep Fep_comp))).
exact (Fd_mono T h h' H _).
Qed.

(* the round trip of T through level n *)
Definition round (n : nat) : CONT T T := ccomp (emb (q n)) (prj (q n)).

Lemma delta_round (n : nat) : delta (round n) = round (S n).
Proof.
unfold delta, round. rewrite (Fd_round T (gDn F n) (q n)).
assert (E := alpha_level F Fep Fep_comp Fep_lub n).
apply CONT_equal. extensionality t.
change (fonc (emb al) (fonc (emb (grn F Fep n))
    (fonc (prj (grn F Fep n)) (fonc (prj al) t))) =
  fonc (emb (q (S n))) (fonc (prj (q (S n))) t)).
rewrite <- E. reflexivity.
Qed.

(* the round trips are below every prefixed point of delta *)
Lemma round_le (h : CONT T T) :
(forall t, fonc (delta h) t <= fonc h t) ->
forall n t, fonc (round n) t <= fonc h t.
Proof.
intros Hh n. induction n as [ | n IH]; intro t.
- change (fonc (emb (q 0)) (fonc (prj (q 0)) t) <= fonc h t).
  apply (emb_least (gDn F 0) T (q 0)).
  intro x. destruct x, (fonc (prj (q 0)) t). apply refl.
- rewrite <- delta_round.
  apply (trans _ (fonc (delta h) t)); [ | apply Hh].
  exact (delta_mono (round n) h IH t).
Qed.

(* the identity is the least prefixed point of delta *)
Lemma id_least_prefix (h : CONT T T) :
(forall t, fonc (delta h) t <= fonc h t) -> forall t, t <= fonc h t.
Proof.
intros Hh t.
apply (proj2 (gq_lub F Fep t)).
intros y (n & Hy). subst y.
exact (round_le h Hh n t).
Qed.

(* canonicity: the identity of T is the least fixed point of delta *)
Theorem canonicity : is_least_fixpoint (X := CONT_DCPO T T) delta (idC T).
Proof.
split; [exact delta_id | ].
intros h Hh t. change (t <= fonc h t).
apply id_least_prefix. intro u. rewrite Hh. apply refl.
Qed.

End Canonicity.
