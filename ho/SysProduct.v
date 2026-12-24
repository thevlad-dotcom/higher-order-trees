(* The product of a family of CPOs; a system as one equation on a product. *)
From Stdlib Require Import FunctionalExtensionality ProofIrrelevance.
From HO Require Export SysFunctor.

Unset Implicit Arguments.

(* the product of a family of CPOs, ordered component by component *)
Section Product.

Variable I : Type.
Variable X : I -> CPO.

Definition PI_Poset : Poset :=
{| carrier := forall i, X i;
   ord := fun f g => forall i, f i <= g i;
   refl := ltac:(cbn; intros; apply refl);
   trans := ltac:(cbn; intros; eapply trans; eauto);
   antisym := ltac:(cbn; intros; extensionality w; apply antisym; auto) |}.

(* the components of the members of a set *)
Definition ppr (S : Setof PI_Poset) (i : I) : Setof (X i) :=
fmap S (fun f => f i).

Lemma ppr_directed (S : Setof PI_Poset) (i : I) :
is_directed S -> is_directed (ppr S i).
Proof.
intros (Hne & Hd). split.
- apply not_empty_member. apply not_empty_member in Hne.
  destruct Hne as (f & Hm). exists (f i). now exists f.
- intros x y (f1 & Hm1 & ->) (f2 & Hm2 & ->).
  destruct (Hd _ _ Hm1 Hm2) as (f & Hm & H1 & H2).
  exists (f i). split; [now exists f | split; [apply H1 | apply H2]].
Qed.

Lemma ppr_lub (S : Setof PI_Poset) (Hd : is_directed S) :
is_lub S (fun i => lub (ppr S i) (ppr_directed S i Hd)).
Proof.
split.
- intros f Hf i.
  apply (proj1 (lub_is_lub (ppr S i) (ppr_directed S i Hd))). now exists f.
- intros g Hg i.
  apply (proj2 (lub_is_lub (ppr S i) (ppr_directed S i Hd))).
  intros y (f & Hf & ->). exact (Hg f Hf i).
Qed.

Definition PI_DCPO : DCPO :=
{| dcpo_poset := PI_Poset;
   lub := fun S Hd => fun i => lub (ppr S i) (ppr_directed S i Hd);
   lub_is_lub := ppr_lub |}.

Definition PI_CPO : CPO :=
{| dcpo_cpo := PI_DCPO; bot := fun i => @bot (X i);
   bot_least := fun x i => @bot_least (X i) (x i) |}.

(* lubs in the product are lubs in every component *)
Lemma pi_lub_at (S : Setof PI_DCPO) (l : PI_DCPO) (i : I) :
is_directed S -> is_lub S l -> is_lub (ppr S i) (l i).
Proof.
intros Hd Hl.
rewrite (is_lub_unique S _ _ Hl (ppr_lub S Hd)).
apply lub_is_lub.
Qed.

(* the factor of index i *)
Lemma pi_at_continuous (i : I) :
is_continuous (P1 := PI_DCPO) (P2 := X i) (fun z => z i).
Proof.
apply mono_commutes_implies_continuous.
- intros x y H. exact (H i).
- intros S l Hd Hl. exact (pi_lub_at S l i Hd Hl).
Qed.

Definition pi_at (i : I) : CONT PI_CPO (X i) :=
@Build_CONT PI_DCPO (X i) (fun z => z i) (pi_at_continuous i).

End Product.

(* a continuous function on every component, on the products *)
Section PiMap.

Variable I : Type.
Variables Y Z : I -> CPO.
Variable g : forall i, CONT (Y i) (Z i).

Definition pimap_fun (y : PI_CPO I Y) : PI_CPO I Z := fun i => fonc (g i) (y i).

Lemma pimap_continuous :
is_continuous (P1 := PI_DCPO I Y) (P2 := PI_DCPO I Z) pimap_fun.
Proof.
apply mono_commutes_implies_continuous.
- intros x y H i.
  apply (continuous_implies_monotonic _ (cont (g i))). exact (H i).
- intros S l Hd Hl.
  assert (Hi : forall i, is_lub (fmap (ppr I Y S i) (fonc (g i)))
    (fonc (g i) (l i))).
  { intro i.
    exact (continuous_implies_commutes_with_lub _ (cont (g i)) _ _
      (ppr_directed I Y S i Hd) (pi_lub_at I Y S l i Hd Hl)). }
  split.
  + intros y (x & Hx & ->) i.
    apply (proj1 (Hi i)). exists (x i). split; [now exists x | reflexivity].
  + intros w Hw i. apply (proj2 (Hi i)).
    intros y (z & (x & Hx & ->) & ->).
    exact (Hw (pimap_fun x) (ex_intro _ x (conj Hx eq_refl)) i).
Qed.

Definition pimap : CONT (PI_CPO I Y) (PI_CPO I Z) :=
@Build_CONT (PI_DCPO I Y) (PI_DCPO I Z) pimap_fun pimap_continuous.

End PiMap.

(* a system is one equation on the product of its unknowns *)
Section SysProduct.

Variable I : Type.
Variable G : I -> PSADM I.

Local Abbreviation T := (ST I G).

(* the solution, as one CPO, and F applied to it *)
Definition SP : CPO := PI_CPO I T.
Definition SFP : CPO := PI_CPO I (SF I G T).

(* fold and unfold between F SP and SP *)
Definition Pfold : CONT SFP SP := pimap I (SF I G T) T (Sfold I G).
Definition Punfold : CONT SP SFP := pimap I T (SF I G T) (Sunfold I G).

(* SP is in continuous bijection with F SP *)
Theorem prod_fold_unfold (z : SP) : fonc Pfold (fonc Punfold z) = z.
Proof.
extensionality i. exact (sys_fold_unfold I G i (z i)).
Qed.

Theorem prod_unfold_fold (s : SFP) : fonc Punfold (fonc Pfold s) = s.
Proof.
extensionality i. exact (sys_unfold_fold I G i (s i)).
Qed.

(* the solutions of the system are the factors of SP *)
Definition factor (i : I) : CONT SP (T i) := pi_at I T i.

(* delta on SP, for a function given on every factor *)
Definition Pdelta (h : FEND I T) : CONT SP SP :=
ccomp Pfold (ccomp (pimap I (SF I G T) (SF I G T) (SFact I G T h)) Punfold).

Lemma Pdelta_factors (h : FEND I T) :
Pdelta h = pimap I T T (Sdelta I G h).
Proof.
now apply CONT_equal.
Qed.

(* canonicity on SP: the identity is the least fixed point of delta *)
Theorem prod_delta_id : Pdelta (fend_id I T) = idC SP.
Proof.
rewrite Pdelta_factors, sys_delta_id. now apply CONT_equal.
Qed.

(* the element of SP that is x at index i and least elsewhere *)
Definition at_index (i : I) (x : T i) : SP :=
fun j => match oracle (j = i) with
| left e => eq_rect_r (fun j => T j) x e
| right _ => @bot (T j)
end.

Lemma at_index_at (i : I) (x : T i) : at_index i x i = x.
Proof.
unfold at_index. destruct (oracle (i = i)) as [e | ne]; [ | now elim ne].
now rewrite (proof_irrelevance _ e eq_refl).
Qed.

Theorem prod_delta_least (h : FEND I T) :
(forall z, fonc (Pdelta h) z <= fonc (pimap I T T h) z) ->
forall z, z <= fonc (pimap I T T h) z.
Proof.
intros H z i.
apply (sys_delta_least I G h). intros j x.
assert (Hj := H (at_index j x) j).
rewrite Pdelta_factors in Hj.
change (fonc (Sdelta I G h j) (at_index j x j) <=
  fonc (h j) (at_index j x j)) in Hj.
now rewrite at_index_at in Hj.
Qed.

End SysProduct.
