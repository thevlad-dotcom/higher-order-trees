From Stdlib Require Import Classical FunctionalExtensionality.
From HO Require Export Cases.

Unset Implicit Arguments.

(* bisimilar trees over a signature are equal *)
Section ITBisim.

Variable F : SIG.
Variable D : DCPO.

Local Abbreviation okD := (ok (sA F) (sLf F) (sBf F) D).
Local Abbreviation RT := (Root (sA F) (sLf F) (sBf F) D).
Local Abbreviation KD := (Kid (sA F) (sLf F) (sBf F) D).

(* related trees are both undefined, equal returns, or nodes of the same operation *)
Definition it_bisim (R : itree F D -> itree F D -> Prop) : Prop :=
forall t t', R t t' ->
  (t = fbot F D /\ t' = fbot F D) \/
  (exists x, t = pure F D x /\ t' = pure F D x) \/
  (exists a u (k k' : CONT (sB F a) (itree F D)),
     t = impureC F D a u k /\ t' = impureC F D a u k' /\
     forall y, R (fonc k y) (fonc k' y)).

Theorem it_bisim_eq (R : itree F D -> itree F D -> Prop) :
it_bisim R -> forall t t', R t t' -> t = t'.
Proof.
intro HR.
apply (bisim_eq (sA F) (sLf F) (sBf F) D R).
intros t t' Ht.
destruct (HR t t' Ht) as [(E1 & E2) | [(x & E1 & E2) | (a & u & k & k' & E1 & E2 & Hk)]];
  subst t t'.
- split; [reflexivity | ].
  intros l x Hl. rewrite (Root_fbot F D) in Hl. discriminate.
- split; [reflexivity | ].
  intros l y Hl Hok. rewrite (Root_pure F D x) in Hl.
  apply (lift_inj F D) in Hl. subst l.
  unfold okD, ok, lret in Hok. cbn in Hok. discriminate.
- split; [now rewrite !(Root_impureC F D a u) | ].
  intros l (a' & y) Hl Hok. rewrite (Root_impureC F D a u k) in Hl.
  apply (lift_inj F D) in Hl. subst l.
  unfold okD, ok, lop in Hok. cbn in Hok. injection Hok as Hok. subst a'.
  change (R (KD (impureC F D a u k) (sg (sA F) (fun a => sB F a) a y))
    (KD (impureC F D a u k') (sg (sA F) (fun a => sB F a) a y))).
  rewrite (Kid_impureC F D a u k y), (Kid_impureC F D a u k' y).
  apply Hk.
Qed.

End ITBisim.
