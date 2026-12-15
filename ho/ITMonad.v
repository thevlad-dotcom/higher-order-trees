From Stdlib Require Import Classical FunctionalExtensionality.
From Monad Require Import Monad.
From HO Require Export Free.

Section ITMonad.

Variable A : Type.
Variable L : A -> DCPO.
Variable B : A -> DCPO.

Local Coercion cont_fun : CONT >-> Funclass.

(* the interaction trees form a monad *)
Definition ITM : MONAD.
Proof.
refine {|
  functor := IT A L B;
  ret := ret_tree A L B;
  ret_continuous := ret_tree_continuous A L B;
  bind := fun D E m k => bindC A L B D E k m;
  bind_continuous_fst := fun D E k => cont (bindC A L B D E k);
  bind_continuous_snd := fun D E m => bind_continuous_f A L B D E m;
  Monad.Monad.bind_strict := bind_strict A L B;
  ret_right := bind_ret_r A L B;
  ret_left := fun D E d k => bind_ret_l A L B D E k d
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
  (fun D t => interp A L B M hd D t)
  (fun D => cont (interp A L B M hd D))
  (interp_strict A L B M hd)
  (interp_ret A L B M hd) _).
intros D E m k.
etransitivity; [apply (interp_bind A L B M hd D E k m)|].
cbn. f_equal; try now apply CONT_equal.
Defined.

(* freeness: it is the only one that interprets the operations by hd *)
Theorem ITM_free (theta : MONAD_MORPHISM ITM M) :
(forall a u, theta (B a) (trigger A L B a u) = hd a u) ->
forall D t, theta D t = interp_mor D t.
Proof.
intros Htrig D t.
apply (interp_unique A L B M hd
  (fun D => mkC (theta D) (@mmor_continuous ITM M theta D))).
- intro D0. exact (@mmor_strict ITM M theta D0).
- intros D0 d. exact (@mmor_ret ITM M theta D0 d).
- intros D0 E f t0.
  etransitivity; [exact (@mmor_bind ITM M theta D0 E t0 f)|].
  cbn. f_equal; try now apply CONT_equal.
- exact Htrig.
Qed.

Theorem interp_mor_trigger (a : A) (u : L a) :
interp_mor (B a) (trigger A L B a u) = hd a u.
Proof.
exact (interp_trigger A L B M hd a u).
Qed.

(* on an operation node: the operation, then the subtrees *)
Theorem interp_mor_vis (D : DCPO) (a : A) (u : L a)
(k : CONT (B a) (IT A L B D)) :
interp_mor D (vis A L B D a u (sgextC A B (IT A L B D) a k)) =
bind M (B a) D (fonc (hd a) u) (ccomp (interp A L B M hd D) k).
Proof.
change (cont_fun (interp A L B M hd D)
  (vis A L B D a u (sgextC A B (IT A L B D) a k)) =
  bind M (B a) D (fonc (hd a) u) (ccomp (interp A L B M hd D) k)).
unfold interp. rewrite foldA_vis.
f_equal. apply CONT_equal. extensionality b.
change (cont_fun (foldA A L B M hd D D (retM M D))
  (sgext A (fun a => B a) (IT A L B D) a (fonc k)
     (sg A (fun a => B a) a b)) =
  cont_fun (foldA A L B M hd D D (retM M D)) (fonc k b)).
rewrite sgext_at. reflexivity.
Qed.

End ITMonad.
