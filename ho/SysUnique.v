(* The solution of a system is the only canonical one. *)
From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export SysProduct LimColim.

Unset Implicit Arguments.

Section SysUniqueGen.

Variable I : Type.
Variable F : (I -> CPO) -> I -> CPO.
Variable Fep : forall X Y : I -> CPO, FEP I X Y -> FEP I (F X) (F Y).

Hypothesis Fep_comp : forall (X Y Z : I -> CPO) (p : FEP I X Y)
  (q : FEP I Y Z) (i : I),
  ep_comp (F X i) (F Y i) (F Z i) (Fep X Y p i) (Fep Y Z q i) =
  Fep X Z (fep_comp I X Y Z p q) i.

Hypothesis Fep_lub : forall (X : I -> CPO) (Y : nat -> I -> CPO)
  (q : forall n, FEP I (Y n) X), incr I X Y q -> tends I X Y q ->
  forall (i : I) (s : F X i), is_lub (fun y => exists n,
     y = fonc (emb (Fep (Y n) X (q n) i))
           (fonc (prj (Fep (Y n) X (q n) i)) s)) s.

Variable Fact : forall X : I -> CPO, FEND I X -> FEND I (F X).

Hypothesis Fact_round : forall (X Y : I -> CPO) (q : FEP I Y X) (i : I),
  Fact X (fround I X Y q) i = ccomp (emb (Fep Y X q i)) (prj (Fep Y X q i)).

Local Abbreviation T := (sT I F Fep).
Local Abbreviation Dn := (sDn I F).
Local Abbreviation pn := (spn I F Fep).
Local Abbreviation q := (sq I F Fep).
Local Abbreviation rn := (srn I F Fep).
Local Abbreviation al := (salpha I F Fep Fep_comp Fep_lub).

(* pairs from F T i are determined by their levels *)
Lemma spairs_eq_F (i : I) (B : DCPO) (P P' : EP (F T i) B) :
(forall n, ep_comp (F (Dn n) i) (F T i) B (rn n i) P =
           ep_comp (F (Dn n) i) (F T i) B (rn n i) P') -> P = P'.
Proof.
intro H. apply EP_equal.
apply (cone_agree (fun k => Dn (S k) i : DCPO) (fun k => pn (S k) i)
  (F T i) (fun n => rn n i) (srn_compat I F Fep Fep_comp i) B).
- exact (srn_lub I F Fep Fep_lub i).
- intros n x. exact (f_equal (fun p => fonc (emb p) x) (H n)).
Qed.

(* another solution, or more generally pairs from F X to X *)
Variable X : I -> CPO.
Variable beta : FEP I (F X) X.

(* the pairs from the levels of the chain to X *)
Definition sux0 : FEP I (sU I) X := fun i =>
{| emb := @Build_CONT UP (X i) (fun _ => @bot (X i))
     (cst_is_continuous (P1 := UP) (P2 := X i) (@bot (X i)));
   prj := @Build_CONT (X i) UP (fun _ => tt)
     (cst_is_continuous (P1 := X i) (P2 := UP) tt);
   prj_emb := fun x : unit => match x with tt => eq_refl end;
   emb_prj := fun y => @bot_least (X i) y |}.

Definition sux (n : nat) : FEP I (Dn n) X :=
nat_rect (fun n => FEP I (Dn n) X) sux0
  (fun k uk => fep_comp I (F (Dn k)) (F X) X (Fep (Dn k) X uk) beta) n.

Lemma sux_compat (n : nat) :
fep_comp I (Dn n) (Dn (S n)) X (pn n) (sux (S n)) = sux n.
Proof.
induction n as [ | k IH].
- extensionality i. apply ep_U_unique.
- extensionality i.
  change (ep_comp (F (Dn k) i) (F (Dn (S k)) i) (X i)
    (Fep (Dn k) (Dn (S k)) (pn k) i)
    (ep_comp (F (Dn (S k)) i) (F X i) (X i)
       (Fep (Dn (S k)) X (sux (S k)) i) (beta i)) =
    ep_comp (F (Dn k) i) (F X i) (X i) (Fep (Dn k) X (sux k) i) (beta i)).
  rewrite <- ep_comp_assoc. rewrite Fep_comp. rewrite IH. reflexivity.
Qed.

Lemma sux_compat_at (i : I) (n : nat) :
ep_comp (Dn n i) (Dn (S n) i) (X i) (pn n i) (sux (S n) i) = sux n i.
Proof.
exact (f_equal (fun p : FEP I (Dn n) X => p i) (sux_compat n)).
Qed.

(* the mediating pairs from T to X *)
Definition siota : FEP I T X := fun i =>
med (fun n => Dn n i : DCPO) (fun n => pn n i) (X i)
  (fun n => sux n i) (sux_compat_at i).

Lemma siota_level (n : nat) :
fep_comp I (Dn n) T X (q n) siota = sux n.
Proof.
extensionality i.
exact (med_comp (fun n => Dn n i : DCPO) (fun n => pn n i) (X i)
  (fun n => sux n i) (sux_compat_at i) n).
Qed.

(* siota commutes with alpha and beta *)
Lemma siota_alg (i : I) :
ep_comp (F T i) (T i) (X i) (al i) (siota i) =
ep_comp (F T i) (F X i) (X i) (Fep T X siota i) (beta i).
Proof.
apply spairs_eq_F. intro n.
rewrite <- !ep_comp_assoc.
rewrite (salpha_level I F Fep Fep_comp Fep_lub).
transitivity (sux (S n) i).
- exact (f_equal (fun p : FEP I (Dn (S n)) X => p i) (siota_level (S n))).
- change (sux (S n) i = ep_comp (F (Dn n) i) (F X i) (X i)
    (ep_comp (F (Dn n) i) (F T i) (F X i)
       (Fep (Dn n) T (q n) i) (Fep T X siota i)) (beta i)).
  rewrite Fep_comp. rewrite siota_level. reflexivity.
Qed.

(* unfold with beta, h on the components, fold with beta *)
Definition sdeltaX (h : FEND I X) : FEND I X :=
fun i => ccomp (emb (beta i)) (ccomp (Fact X h i) (prj (beta i))).

(* the round trips of X through T are a fixed point of sdeltaX *)
Lemma sdeltaX_round : sdeltaX (fround I X T siota) = fround I X T siota.
Proof.
extensionality i. unfold sdeltaX. rewrite (Fact_round X T siota i).
assert (Hi := siota_alg i).
apply CONT_equal. extensionality x.
change (fonc (emb (ep_comp (F T i) (F X i) (X i) (Fep T X siota i) (beta i)))
    (fonc (prj (ep_comp (F T i) (F X i) (X i) (Fep T X siota i) (beta i))) x) =
  fonc (emb (siota i)) (fonc (prj (siota i)) x)).
rewrite <- Hi.
change (fonc (emb (siota i)) (sfold I F Fep Fep_comp i
  (sunfold I F Fep Fep_comp i (fonc (prj (siota i)) x))) =
  fonc (emb (siota i)) (fonc (prj (siota i)) x)).
now rewrite (sfold_unfold I F Fep Fep_comp).
Qed.

(* the identities of X are below every fixed point of sdeltaX *)
Hypothesis X_canon : forall h : FEND I X, sdeltaX h = h ->
  forall i x, x <= fonc (h i) x.

(* the pairs from T to X are bijections that commute with alpha and beta *)
Theorem sys_unique_gen :
exists j : FEP I T X,
  (forall i, ep_comp (F T i) (T i) (X i) (al i) (j i) =
     ep_comp (F T i) (F X i) (X i) (Fep T X j i) (beta i)) /\
  (forall i (t : T i), fonc (prj (j i)) (fonc (emb (j i)) t) = t) /\
  (forall i (x : X i), fonc (emb (j i)) (fonc (prj (j i)) x) = x).
Proof.
exists siota. split; [exact siota_alg | split].
- intros i t. apply prj_emb.
- intros i x. apply antisym; [apply emb_prj | ].
  exact (X_canon (fround I X T siota) sdeltaX_round i x).
Qed.

End SysUniqueGen.

(* uniqueness for the systems built with the rules *)
Section SysUnique.

Variable I : Type.
Variable G : I -> PSADM I.

Local Abbreviation T := (ST I G).

(* another solution: a continuous bijection at every index *)
Variable X : I -> CPO.
Variable b : forall i, CONT (SF I G X i) (X i).
Variable b' : forall i, CONT (X i) (SF I G X i).
Hypothesis b'_b : forall i s, fonc (b' i) (fonc (b i) s) = s.
Hypothesis b_b' : forall i x, fonc (b i) (fonc (b' i) x) = x.

(* delta of the other solution *)
Definition XdeltaS (h : FEND I X) : FEND I X :=
fun i => ccomp (b i) (ccomp (SFact I G X h i) (b' i)).

(* its identities are below every fixed point of its delta *)
Hypothesis X_canon : forall h : FEND I X, XdeltaS h = h ->
  forall i x, x <= fonc (h i) x.

Definition bpair : FEP I (SF I G X) X := fun i =>
{| emb := b i; prj := b' i; prj_emb := b'_b i;
   emb_prj := fun x => eq_ind_r (fun u : X i => u <= x) (refl x) (b_b' i x) |}.

(* T i and X i are in continuous bijection, at every index *)
Theorem sys_unique :
exists (f : forall i, CONT (T i) (X i)) (g : forall i, CONT (X i) (T i)),
  (forall i t, fonc (g i) (fonc (f i) t) = t) /\
  (forall i x, fonc (f i) (fonc (g i) x) = x).
Proof.
destruct (sys_unique_gen I (SF I G) (SFep I G) (SFep_comp I G)
  (SFep_lub I G) (SFact I G) (SFact_round I G) X bpair X_canon)
  as (j & _ & H1 & H2).
exists (fun i => emb (j i)), (fun i => prj (j i)). now split.
Qed.

(* the product of the T i and the product of the X i are in bijection *)
Theorem prod_unique :
exists (f : CONT (SP I G) (PI_CPO I X)) (g : CONT (PI_CPO I X) (SP I G)),
  (forall z, fonc g (fonc f z) = z) /\ (forall w, fonc f (fonc g w) = w).
Proof.
destruct sys_unique as (f & g & H1 & H2).
exists (pimap I T X f), (pimap I X T g). split.
- intro z. extensionality i. apply H1.
- intro w. extensionality i. apply H2.
Qed.

End SysUnique.
