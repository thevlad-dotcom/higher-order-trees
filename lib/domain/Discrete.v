From Stdlib Require Import Classical IndefiniteDescription.
From Domain Require Export CPO.

Definition discrete_le{A:Type} : A -> A -> Prop := eq.


Lemma discrete_le_refl{A:Type} (a:A): discrete_le a a.
Proof.
reflexivity.
Qed.

Lemma discrete_le_trans{A:Type} (a a' a'': A):
    discrete_le a a' -> discrete_le a' a'' -> discrete_le a a''.
Proof.
intros Hle1 Hle2.
etransitivity;eauto.
Qed.

Lemma discrete_le_antisym{A:Type} (a a': A):
discrete_le a a' -> discrete_le a' a -> a = a'.
Proof.
intros Hleq _; assumption.
Qed.

Definition discrete_Poset (A:Type) : Poset :=
{|
  carrier :=  A;
  ord := discrete_le;
  refl := discrete_le_refl;
  trans := discrete_le_trans;
  antisym := discrete_le_antisym
|}.

    

Lemma discrete_directed{A:Type}(T:Setof A):
 is_directed (P := discrete_Poset A) T <-> (exists x, T = single x).
Proof.
split; intro Hs.
-
  destruct Hs as (Hne & Hd).
  rewrite not_empty_member in Hne.
  destruct Hne as (y & Hmy).
  cbn in y.
  exists y.
  apply set_equal; intro u; split; intro Hmu.
  +
   rewrite member_single_iff.
   specialize (Hd _ _ Hmy Hmu).
   destruct Hd as (z & Hmz & He1 & He2).
   etransitivity;eauto.
  +
   rewrite member_single_iff in Hmu; now subst.   
 -
   destruct Hs as (x & Hx);subst.
   split.
   +
    apply single_not_empty.
   +
    intros u v Hmu Hmv.
    rewrite member_single_iff in Hmu,Hmv; subst.
    exists x; repeat split; reflexivity.
 Qed.      

Lemma discrete_lub{A:Type}(T: Setof A):
is_directed (P :=(discrete_Poset A)) T -> 
 {x : A | is_lub (P :=(discrete_Poset A)) T x}.
Proof.
intro Hd.
rewrite  discrete_directed in Hd; subst.
apply constructive_indefinite_description.
destruct Hd as (y & Heq);subst.
exists y.
apply @is_lub_single.
Qed.



Definition discrete_DCPO (A:Type) : DCPO :=
    {|
      dcpo_poset := discrete_Poset A;
      lub  := fun S Hd => proj1_sig (discrete_lub S Hd);
      lub_is_lub := fun S Hd => proj2_sig (discrete_lub S Hd)
    |}.


Lemma from_discrete_mono{A:Type}{B:DCPO}
(f : A -> B): is_monotonic (P1 := discrete_Poset _) f.
Proof.
intros u v Hle.
inversion Hle; subst; apply refl.
Qed.

Lemma from_discrete_cont{A:Type}{B:DCPO}
(f : A -> B): is_continuous (P1 := discrete_DCPO _) f.
Proof.
rewrite continuous_iff_mono_commutes.
split; [apply from_discrete_mono | ].
intros K l Hd Hl.
apply  discrete_directed in Hd.
destruct Hd as (x & Hk); subst.
rewrite fmap_single.
assert (Heq : x = l).
{
 apply (@is_lub_unique (discrete_Poset A) (single x)); [ | exact Hl].
 apply (@is_lub_single (discrete_Poset A)).
}
subst l.
apply is_lub_single.
Qed.
