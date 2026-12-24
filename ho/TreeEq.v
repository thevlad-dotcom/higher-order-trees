From Stdlib Require Import FunctionalExtensionality.
From HO Require Export DomainFunctor DomEqGen.

Unset Implicit Arguments.

(* the solution of X = G X, for a construction G with a least element *)
Section Solution.

Variable G : PADM.

Definition solT : CPO := gT (pob G) (ar G).

Definition sfoldC : CONT (pob G solT) solT := gfoldC (pob G) (ar G) (ar_comp G).

Definition sunfoldC : CONT solT (pob G solT) := gunfoldC (pob G) (ar G) (ar_comp G).

Theorem sfold_unfold (t : solT) : fonc sfoldC (fonc sunfoldC t) = t.
Proof.
exact (gfold_unfold (pob G) (ar G) (ar_comp G) t).
Qed.

Theorem sunfold_fold (s : pob G solT) : fonc sunfoldC (fonc sfoldC s) = s.
Proof.
exact (gunfold_fold (pob G) (ar G) (ar_comp G) (ar_lub G) s).
Qed.

(* the isomorphism maps the least element to the least element *)
Lemma sfold_bot : fonc sfoldC (@bot (pob G solT)) = @bot solT.
Proof.
apply antisym; [ | apply @bot_least].
rewrite <- (sfold_unfold (@bot solT)).
apply (continuous_implies_monotonic _ (cont sfoldC)).
apply @bot_least.
Qed.

Lemma sunfold_bot : fonc sunfoldC (@bot solT) = @bot (pob G solT).
Proof.
rewrite <- sfold_bot. apply sunfold_fold.
Qed.

End Solution.
