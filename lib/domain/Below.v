From Stdlib Require Import ProofIrrelevance.
From Domain Require Export CPO.

Unset Implicit Arguments.

(* the elements of a CPO below a given element form a CPO *)
Section Below.

Variable C : CPO.
Variable c : C.

Record Below : Type := mkB { bval : C; bval_le : bval <= c }.

Lemma below_equal (x y : Below) : bval x = bval y -> x = y.
Proof.
destruct x as [x Hx], y as [y Hy]. cbn. intro H. subst y.
f_equal. apply proof_irrelevance.
Qed.

Definition below_le (x y : Below) : Prop := bval x <= bval y.

Definition Below_Poset : Poset :=
{| carrier := Below;
   ord := below_le;
   refl := fun x => refl (bval x);
   trans := fun x y z H1 H2 => trans _ _ _ H1 H2;
   antisym := fun x y H1 H2 => below_equal x y (antisym _ _ H1 H2) |}.

Lemma bval_monotonic : is_monotonic (P1 := Below_Poset) (P2 := C) bval.
Proof.
intros x y H. exact H.
Qed.

Lemma bval_directed (S : Setof Below_Poset) :
is_directed S -> is_directed (P := C) (fmap S bval).
Proof.
exact (monotonic_directed (P1 := Below_Poset) (P2 := C) S bval bval_monotonic).
Qed.

Lemma below_lub_le (S : Setof Below_Poset) (Hd : is_directed S) :
lub (d := C) (fmap S bval) (bval_directed S Hd) <= c.
Proof.
apply (proj2 (lub_is_lub (d := C) _ (bval_directed S Hd))).
intros y (x & _ & ->). exact (bval_le x).
Qed.

Definition below_lub (S : Setof Below_Poset) (Hd : is_directed S) :
Below_Poset :=
mkB (lub (d := C) (fmap S bval) (bval_directed S Hd)) (below_lub_le S Hd).

Lemma below_lub_is_lub (S : Setof Below_Poset) (Hd : is_directed S) :
is_lub S (below_lub S Hd).
Proof.
destruct (lub_is_lub (d := C) _ (bval_directed S Hd)) as (Hu & Hl).
split.
- intros y Hy. apply Hu. now exists y.
- intros z Hz. apply Hl. intros y (x & Hx & ->). exact (Hz x Hx).
Qed.

Definition Below_DCPO : DCPO :=
{| dcpo_poset := Below_Poset;
   lub := below_lub;
   lub_is_lub := below_lub_is_lub |}.

Definition below_bot : Below := mkB bot (bot_least c).

Definition Below_CPO : CPO :=
{| dcpo_cpo := Below_DCPO;
   bot := below_bot;
   bot_least := fun x : Below => bot_least (bval x) |}.

(* the inclusion is continuous *)
Lemma bval_continuous : is_continuous (P1 := Below_DCPO) (P2 := C) bval.
Proof.
apply mono_commutes_implies_continuous; [exact bval_monotonic | ].
intros S l Hd Hl.
assert (E : l = below_lub S Hd)
  by exact (is_lub_unique (P := Below_Poset) S _ _ Hl (below_lub_is_lub S Hd)).
subst l. exact (lub_is_lub (d := C) _ (bval_directed S Hd)).
Qed.

(* a function to the elements below c is continuous if it is so in C *)
Lemma to_below_continuous (X : DCPO) (f : X -> Below) :
is_continuous (P1 := X) (P2 := C) (fun x => bval (f x)) ->
is_continuous (P1 := X) (P2 := Below_DCPO) f.
Proof.
intro Hc.
assert (Hm : is_monotonic (P1 := X) (P2 := Below_Poset) f).
{ intros x y H. exact (continuous_implies_monotonic _ Hc x y H). }
apply mono_commutes_implies_continuous; [exact Hm | ].
intros S l Hd Hl.
destruct (continuous_implies_commutes_with_lub _ Hc S l Hd Hl) as (Hu & Hle).
split.
- intros y (x & Hx & ->). apply Hm. exact (proj1 Hl x Hx).
- intros z Hz. apply (Hle (bval z)).
  intros y (x & Hx & ->). apply (Hz (f x)). now exists x.
Qed.

End Below.
