From Stdlib Require Import FunctionalExtensionality.
From HO Require Export TreeIface.

Unset Implicit Arguments.

(* the trees over the signature at T, and the isomorphism with T *)
Section Alpha.

Variable A : Type.
Variables GL GB : A -> ADM.
Variable D : DCPO.

Local Abbreviation T := (TS A GL GB D).
Local Abbreviation L := (fun a => ob (GL a) T).
Local Abbreviation B := (fun a => ob (GB a) T).

(* the signature at T: its arguments and responses are fixed *)
Local Abbreviation cL := (fun a => const_adm (L a)).
Local Abbreviation cB := (fun a => const_adm (B a)).

(* the trees over the signature at T *)
Definition TF : CPO := TS A cL cB D.

(* alpha: a return to a return, a node to a node *)
Definition alpha : CONT TF (T) :=
tfold A cL cB D (T) (tretC A GL GB D) (tnodeC A GL GB D).

(* its inverse *)
Definition alpha_inv : CONT T (TF) :=
tfold A GL GB D (TF) (tretC A cL cB D) (tnodeC A cL cB D).

Lemma alpha_bot : fonc alpha (tbot A cL cB D) = tbot A GL GB D.
Proof.
exact (tfold_bot A cL cB D (T) (tretC A GL GB D) (tnodeC A GL GB D)).
Qed.

Lemma alpha_ret (x : D) : fonc alpha (tret A cL cB D x) = tret A GL GB D x.
Proof.
exact (tfold_ret A cL cB D (T) (tretC A GL GB D) (tnodeC A GL GB D) x).
Qed.

Lemma alpha_node (a : A) (u : L a) (k : CONT (B a) TF) :
fonc alpha (tnode A cL cB D a u k) = tnode A GL GB D a u (ccomp alpha k).
Proof.
exact (tfold_node A cL cB D (T) (tretC A GL GB D) (tnodeC A GL GB D) a u k).
Qed.

Lemma alpha_inv_bot : fonc alpha_inv (tbot A GL GB D) = tbot A cL cB D.
Proof.
exact (tfold_bot A GL GB D (TF) (tretC A cL cB D) (tnodeC A cL cB D)).
Qed.

Lemma alpha_inv_ret (x : D) :
fonc alpha_inv (tret A GL GB D x) = tret A cL cB D x.
Proof.
exact (tfold_ret A GL GB D (TF) (tretC A cL cB D) (tnodeC A cL cB D) x).
Qed.

Lemma alpha_inv_node (a : A) (u : L a) (k : CONT (B a) T) :
fonc alpha_inv (tnode A GL GB D a u k) =
tnode A cL cB D a u (ccomp alpha_inv k).
Proof.
exact (tfold_node A GL GB D (TF) (tretC A cL cB D) (tnodeC A cL cB D)
  a u k).
Qed.

(* the two round trips are the identity, by uniqueness of fold *)
Theorem alpha_inv_alpha (m : TF) : fonc alpha_inv (fonc alpha m) = m.
Proof.
rewrite <- (copy_id A cL cB D m) at 2.
apply (tfold_unique A cL cB D (TF) (tretC A cL cB D) (tnodeC A cL cB D)
  (ccomp alpha_inv alpha)).
- change (fonc alpha_inv (fonc alpha (tbot A cL cB D)) = tbot A cL cB D).
  transitivity (fonc alpha_inv (tbot A GL GB D));
    [f_equal; exact alpha_bot | exact alpha_inv_bot].
- intro x. change (fonc alpha_inv (fonc alpha (tret A cL cB D x)) =
    tret A cL cB D x).
  transitivity (fonc alpha_inv (tret A GL GB D x));
    [f_equal; exact (alpha_ret x) | exact (alpha_inv_ret x)].
- intros a u k.
  change (fonc alpha_inv (fonc alpha (tnode A cL cB D a u k)) =
    tnode A cL cB D a u (ccomp (ccomp alpha_inv alpha) k)).
  transitivity (fonc alpha_inv (tnode A GL GB D a u (ccomp alpha k)));
    [f_equal; exact (alpha_node a u k) | ].
  etransitivity; [exact (alpha_inv_node a u (ccomp alpha k)) | ].
  f_equal. now apply CONT_equal.
Qed.

Theorem alpha_alpha_inv (t : T) : fonc alpha (fonc alpha_inv t) = t.
Proof.
rewrite <- (copy_id A GL GB D t) at 2.
apply (tfold_unique A GL GB D (T) (tretC A GL GB D) (tnodeC A GL GB D)
  (ccomp alpha alpha_inv)).
- change (fonc alpha (fonc alpha_inv (tbot A GL GB D)) = tbot A GL GB D).
  transitivity (fonc alpha (tbot A cL cB D));
    [f_equal; exact alpha_inv_bot | exact alpha_bot].
- intro x. change (fonc alpha (fonc alpha_inv (tret A GL GB D x)) =
    tret A GL GB D x).
  transitivity (fonc alpha (tret A cL cB D x));
    [f_equal; exact (alpha_inv_ret x) | exact (alpha_ret x)].
- intros a u k.
  change (fonc alpha (fonc alpha_inv (tnode A GL GB D a u k)) =
    tnode A GL GB D a u (ccomp (ccomp alpha alpha_inv) k)).
  transitivity (fonc alpha (tnode A cL cB D a u (ccomp alpha_inv k)));
    [f_equal; exact (alpha_inv_node a u k) | ].
  etransitivity; [exact (alpha_node a u (ccomp alpha_inv k)) | ].
  f_equal. now apply CONT_equal.
Qed.

End Alpha.

(* the trees are the canonical solution of their equation *)
Section Canonical.

Variable A : Type.
Variables GL GB : A -> ADM.
Variable D : DCPO.

Local Abbreviation G := (tree_padm A GL GB D).

Variable X : CPO.
Variable beta : EP (pob G X) X.

(* a pair from the trees to X that commutes with the isomorphisms *)
Definition tcanon_pair (i : EP (TS A GL GB D) X) : Prop :=
alg_pair (pob G) (ar G) (ar_comp G) (ar_lub G) X beta i.

Theorem trees_canonical :
exists i : EP (TS A GL GB D) X,
  tcanon_pair i /\ forall i', tcanon_pair i' -> i' = i.
Proof.
destruct (dom_eq_canonical (pob G) (ar G) (ar_comp G) (ar_lub G) X beta)
  as (H1 & H2).
eexists. split; [exact H1 | exact H2].
Qed.

End Canonical.
