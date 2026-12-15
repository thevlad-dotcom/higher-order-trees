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

(* the solution of X = F X embeds uniquely into every other solution *)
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

Lemma pairs_eq_T (B : DCPO) (P P' : EP T B) :
(forall n, ep_comp (gDn F n) T B (q n) P =
           ep_comp (gDn F n) T B (q n) P') -> P = P'.
Proof.
intro H. apply EP_equal.
apply (cone_agree DD gp T (fun n => q n) (ep_lim_compat DD gp) B).
- exact (gq_lub F Fep).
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

Lemma alg_level (i : EP T X) : alg_pair i ->
forall n, ep_comp (gDn F n) T X (q n) i = ux n.
Proof.
intros Hi n. induction n as [ | k IH].
- apply ep_U_unique.
- transitivity (ep_comp (F (gDn F k)) T X
    (ep_comp (F (gDn F k)) (F T) T (rn k) alpha) i).
  { now rewrite alpha_level. }
  rewrite ep_comp_assoc. unfold alg_pair in Hi. rewrite Hi.
  rewrite <- ep_comp_assoc.
  change (ep_comp (F (gDn F k)) (F X) X
    (ep_comp (F (gDn F k)) (F T) (F X) (Fep (gDn F k) T (q k)) (Fep T X i))
    beta = ux (S k)).
  rewrite Fep_comp. rewrite IH. reflexivity.
Qed.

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

(* there is exactly one pair from T to X that commutes with alpha and beta *)
Theorem dom_eq_canonical :
alg_pair iota /\ forall i : EP T X, alg_pair i -> i = iota.
Proof.
split; [exact iota_alg | ].
intros i Hi. apply pairs_eq_T. intro n.
rewrite (alg_level i Hi n). symmetry. exact (iota_level n).
Qed.

End DomEqCanon.
