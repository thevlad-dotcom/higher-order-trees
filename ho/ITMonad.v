From Stdlib Require Import Classical FunctionalExtensionality.
From Monad Require Import Monad.
From HO Require Export Free.

Section ITMonad.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).

Local Coercion cont_fun : CONT >-> Funclass.

(* the interaction trees form a monad *)
Definition ITM : MONAD.
Proof.
refine {|
  functor := IT A SL SB;
  ret := ret_tree A SL SB;
  ret_continuous := ret_tree_continuous A SL SB;
  bind := fun D E m k => bindC A SL SB D E k m;
  bind_continuous_fst := fun D E k => cont (bindC A SL SB D E k);
  bind_continuous_snd := fun D E m => bind_continuous_f A SL SB D E m;
  Monad.Monad.bind_strict := bind_strict A SL SB;
  ret_right := bind_ret_r A SL SB;
  ret_left := fun D E d k => bind_ret_l A SL SB D E k d
|}.
intros D E G m k h.
etransitivity; [apply bind_assoc|].
f_equal; try now apply CONT_equal.
Defined.

Variable M : MONAD.
Variable hd : forall a, CONT (L a) (M (B a)).

(* the interpretation is a strict continuous monad morphism *)
Definition interp_mor : MONAD_MORPHISM ITM M.
Proof.
refine (@Build_MONAD_MORPHISM ITM M
  (fun D t => interp A SL SB M hd D t)
  (fun D => cont (interp A SL SB M hd D))
  (interp_strict A SL SB M hd)
  (interp_ret A SL SB M hd) _).
intros D E m k.
etransitivity; [apply (interp_bind A SL SB M hd D E k m)|].
cbn. f_equal; try now apply CONT_equal.
Defined.

(* freeness: it is the only one that interprets the operations by hd *)
Theorem ITM_free (theta : MONAD_MORPHISM ITM M) :
(forall a u, theta (B a) (trigger A SL SB a u) = hd a u) ->
forall D t, theta D t = interp_mor D t.
Proof.
intros Htrig D t.
apply (interp_unique A SL SB M hd
  (fun D => mkC (theta D) (@mmor_continuous ITM M theta D))).
- intro D0. exact (@mmor_strict ITM M theta D0).
- intros D0 d. exact (@mmor_ret ITM M theta D0 d).
- intros D0 E f t0.
  etransitivity; [exact (@mmor_bind ITM M theta D0 E t0 f)|].
  cbn. f_equal; try now apply CONT_equal.
- exact Htrig.
Qed.

Theorem interp_mor_trigger (a : A) (u : L a) :
interp_mor (B a) (trigger A SL SB a u) = hd a u.
Proof.
exact (interp_trigger A SL SB M hd a u).
Qed.

(* on an operation node: the operation, then the subtrees *)
Theorem interp_mor_vis (D : DCPO) (a : A) (u : L a)
(k : CONT (B a) (IT A SL SB D)) :
interp_mor D (vis A SL SB D a u (sgextC A B (IT A SL SB D) a k)) =
bind M (B a) D (fonc (hd a) u) (ccomp (interp A SL SB M hd D) k).
Proof.
change (cont_fun (interp A SL SB M hd D)
  (vis A SL SB D a u (sgextC A B (IT A SL SB D) a k)) =
  bind M (B a) D (fonc (hd a) u) (ccomp (interp A SL SB M hd D) k)).
unfold interp. rewrite foldA_vis.
f_equal. apply CONT_equal. extensionality b.
change (cont_fun (foldA A SL SB M hd D D (retM M D))
  (sgext A (fun a => B a) (IT A SL SB D) a (fonc k)
     (sg A (fun a => B a) a b)) =
  cont_fun (foldA A SL SB M hd D D (retM M D)) (fonc k b)).
rewrite sgext_at. reflexivity.
Qed.

End ITMonad.
