From Stdlib Require Import FunctionalExtensionality.
From HO Require Export TreeAlpha CanonUnique DomEqExamples.

Unset Implicit Arguments.

(* canonicity and uniqueness for the solution of a pointed domain functor *)
Section DomainFunctors.

Variable G : PADM.

Local Abbreviation T := (solT G).

Definition sdelta (h : CONT T T) : CONT T T :=
delta (pob G) (ar G) (ar_comp G) (endo G) h.

Theorem sol_canonical : is_least_fixpoint (X := CONT_DCPO T T) sdelta (idC T).
Proof.
exact (canonicity (pob G) (ar G) (ar_comp G) (ar_lub G) (endo G)
  (endo_id G) (endo_mono G) (endo_round G)).
Qed.

(* the iterates of delta from the least function are the round trips *)
Lemma sdelta_iter (k : nat) :
Nat.iter k sdelta (@bot (CONT_CPO T T)) = round (pob G) (ar G) k.
Proof.
induction k as [ | k IH].
- apply CONT_equal. extensionality t. apply antisym; [apply @bot_least | ].
  change (fonc (emb (ep_lim (fun n => gDn (pob G) n : DCPO)
      (gpn (pob G) (ar G)) 0))
    (fonc (prj (ep_lim (fun n => gDn (pob G) n : DCPO)
      (gpn (pob G) (ar G)) 0)) t) <= @bot T).
  apply emb_least. intro x. destruct x,
    (fonc (prj (ep_lim (fun n => gDn (pob G) n : DCPO)
      (gpn (pob G) (ar G)) 0)) t).
  apply refl.
- change (sdelta (Nat.iter k sdelta (@bot (CONT_CPO T T))) =
    round (pob G) (ar G) (S k)).
  rewrite IH.
  exact (delta_round (pob G) (ar G) (ar_comp G) (ar_lub G) (endo G)
    (endo_round G) k).
Qed.

(* every element of the solution is the lub of the iterates at it *)
Lemma sdelta_iter_lub (t : T) :
is_lub (fun y => exists k,
  y = fonc (Nat.iter k sdelta (@bot (CONT_CPO T T))) t) t.
Proof.
apply (is_lub_ext (fun y => exists n, y = fonc (round (pob G) (ar G) n) t));
  [ | exact (gq_lub (pob G) (ar G) t)].
intro y. split; intros (n & Hn); exists n; rewrite Hn;
  now rewrite sdelta_iter.
Qed.

(* another solution with the same property is in bijection with it *)
Theorem sol_canonical_unique (X : CPO) (beta : EP (pob G X) X) :
is_least_fixpoint (X := CONT_DCPO X X) (deltaX (pob G) (endo G) X beta) (idC X) ->
exists j : EP T X,
  alg_pair (pob G) (ar G) (ar_comp G) (ar_lub G) X beta j /\
  forall x : X, fonc (emb j) (fonc (prj j) x) = x.
Proof.
exact (canonical_unique (pob G) (ar G) (ar_comp G) (ar_lub G) (endo G)
  (endo_round G) X beta).
Qed.

End DomainFunctors.

(* the equation X = (D + nat * X) lifted: delta on the three forms *)
Section ListDelta.

Variable D : DCPO.

Local Abbreviation G := (GList D).
Local Abbreviation T := (solT G).
Local Abbreviation SF X :=
  (sum_fam (const_adm D) (prod_adm (const_adm (NatD)) par_adm) X).
Local Abbreviation fd := (gfoldC (pob G) (ar G) (ar_comp G)).

Lemma list_delta_bot (h : CONT T T) :
fonc (sdelta G h) (fonc fd lbot) = fonc fd lbot.
Proof.
change (gfold (pob G) (ar G) (ar_comp G) (fonc (endo G T h)
  (gunfold (pob G) (ar G) (ar_comp G) (fonc fd lbot))) = fonc fd lbot).
now rewrite (gunfold_fold (pob G) (ar G) (ar_comp G) (ar_lub G)).
Qed.

Lemma list_delta_inl (h : CONT T T) (d : D) :
fonc (sdelta G h) (fonc fd (lift (sinl (SF T) d))) =
fonc fd (lift (sinl (SF T) d)).
Proof.
change (gfold (pob G) (ar G) (ar_comp G) (fonc (endo G T h)
  (gunfold (pob G) (ar G) (ar_comp G) (fonc fd (lift (sinl (SF T) d))))) =
  fonc fd (lift (sinl (SF T) d))).
now rewrite (gunfold_fold (pob G) (ar G) (ar_comp G) (ar_lub G)).
Qed.

Lemma list_delta_inr (h : CONT T T) (n : nat) (t : T) :
fonc (sdelta G h) (fonc fd (lift (sinr (SF T) (n, t)))) =
fonc fd (lift (sinr (SF T) (n, fonc h t))).
Proof.
change (gfold (pob G) (ar G) (ar_comp G) (fonc (endo G T h)
  (gunfold (pob G) (ar G) (ar_comp G) (fonc fd (lift (sinr (SF T) (n, t)))))) =
  fonc fd (lift (sinr (SF T) (n, fonc h t)))).
now rewrite (gunfold_fold (pob G) (ar G) (ar_comp G) (ar_lub G)).
Qed.

(* the iterates of delta keep k nestings *)
Lemma list_iter_inr (k n : nat) (t : T) :
fonc (Nat.iter (S k) (sdelta G) (@bot (CONT_CPO T T)))
  (fonc fd (lift (sinr (SF T) (n, t)))) =
fonc fd (lift (sinr (SF T) (n,
  fonc (Nat.iter k (sdelta G) (@bot (CONT_CPO T T))) t))).
Proof.
exact (list_delta_inr (Nat.iter k (sdelta G) (@bot (CONT_CPO T T))) n t).
Qed.

End ListDelta.
