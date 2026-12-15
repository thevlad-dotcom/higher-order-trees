From Stdlib Require Import FunctionalExtensionality.
From Domain Require Export Product Exp Cont Discrete.
From Monad Require Export Monad.

Set Implicit Arguments.

Section State.

(* states form a set *)
Variable S : Type.
Variable M : MONAD.

Definition DS (D : DCPO) : DCPO := PROD_DCPO D (discrete_DCPO S).

Definition stateT_functor (D : DCPO) : CPO := EXP_CPO S (M (DS D)).

Definition stateT_ret (D : DCPO) (x : D) : stateT_functor D :=
fun s => ret M (DS D) (x, s).

Lemma stateT_ret_continuous (D : DCPO) :
is_continuous (P1 := D) (P2 := stateT_functor D) (@stateT_ret D).
Proof.
apply (@exp_is_continuous D S (M (DS D))).
intro s.
exact (@comp_is_continuous D (DS D) (M (DS D))
 (ret M (DS D)) (fun x => (x, s))
 (ret_continuous M (DS D))
 (@is_continuous_pair_fst D (discrete_DCPO S) s)).
Qed.

(* a function on values and states as a function on pairs *)
Lemma unc_cont (D E : DCPO) (k : CONT D (stateT_functor E)) :
is_continuous (P1 := DS D) (P2 := M (DS E))
 (fun p : D * S => (fonc k (fst p) : S -> M (DS E)) (snd p)).
Proof.
apply (@argwise_continuous D (discrete_DCPO S) (M (DS E))
 (fun p : D * S => (fonc k (fst p) : S -> M (DS E)) (snd p))).
-
 intro x.
 apply from_discrete_cont.
-
 intro s.
 exact (@comp_is_continuous D (EXP_DCPO S (M (DS E))) (M (DS E))
  (fun h : S -> M (DS E) => h s) (fonc k)
  (@apply_exp_cont S (M (DS E)) s) (cont k)).
Qed.

Definition unc (D E : DCPO) (k : CONT D (stateT_functor E)) :
CONT (DS D) (M (DS E)) :=
@Build_CONT (DS D) (M (DS E))
 (fun p : D * S => (fonc k (fst p) : S -> M (DS E)) (snd p))
 (@unc_cont D E k).

Lemma unc_continuous (D E : DCPO) :
is_continuous (P1 := CONT_DCPO D (stateT_functor E))
 (P2 := CONT_DCPO (DS D) (M (DS E))) (@unc D E).
Proof.
apply (@fonc_enough_for_cont (CONT_DCPO D (stateT_functor E))
 (DS D) (M (DS E))).
apply (@exp_is_continuous (CONT_DCPO D (stateT_functor E))
 (D * S) (M (DS E))).
intro p.
exact (@comp_is_continuous (CONT_DCPO D (stateT_functor E))
 (EXP_DCPO S (M (DS E))) (M (DS E))
 (fun h : S -> M (DS E) => h (snd p))
 (fun k : CONT D (stateT_functor E) => fonc k (fst p))
 (@apply_exp_cont S (M (DS E)) (snd p))
 (@eval_is_continuous_snd D (stateT_functor E) (fst p))).
Qed.

Definition stateT_bind (D E : DCPO) (m : stateT_functor D)
(k : CONT D (stateT_functor E)) : stateT_functor E :=
fun s => @bind M (DS D) (DS E) ((m : S -> M (DS D)) s) (@unc D E k).

Lemma stateT_bind_continuous_fst (D E : DCPO)
(k : CONT D (stateT_functor E)) :
is_continuous (P1 := stateT_functor D) (P2 := stateT_functor E)
 (fun m => @stateT_bind D E m k).
Proof.
apply (@exp_is_continuous (stateT_functor D) S (M (DS E))).
intro s.
exact (@comp_is_continuous (EXP_DCPO S (M (DS D))) (M (DS D))
 (M (DS E))
 (fun m' => @bind M (DS D) (DS E) m' (@unc D E k))
 (fun m : S -> M (DS D) => m s)
 (@bind_continuous_fst M (DS D) (DS E) (@unc D E k))
 (@apply_exp_cont S (M (DS D)) s)).
Qed.

Lemma stateT_bind_continuous_snd (D E : DCPO)
(m : stateT_functor D) :
is_continuous (P1 := CONT_DCPO D (stateT_functor E))
 (P2 := stateT_functor E) (fun k => @stateT_bind D E m k).
Proof.
apply (@exp_is_continuous (CONT_DCPO D (stateT_functor E)) S
 (M (DS E))).
intro s.
exact (@comp_is_continuous (CONT_DCPO D (stateT_functor E))
 (CONT_DCPO (DS D) (M (DS E))) (M (DS E))
 (fun K => @bind M (DS D) (DS E) ((m : S -> M (DS D)) s) K)
 (@unc D E)
 (@bind_continuous_snd M (DS D) (DS E) ((m : S -> M (DS D)) s))
 (@unc_continuous D E)).
Qed.

Lemma stateT_bind_strict (D E : DCPO)
(k : CONT D (stateT_functor E)) :
@stateT_bind D E (bot (c := stateT_functor D)) k = bot.
Proof.
extensionality s.
apply (bind_strict M).
Qed.

Lemma stateT_ret_right (D : DCPO) (m : stateT_functor D) :
@stateT_bind D D m
 (@Build_CONT D (stateT_functor D) (@stateT_ret D)
  (stateT_ret_continuous D)) = m.
Proof.
extensionality s.
unfold stateT_bind.
replace (@unc D D _) with
 (@Build_CONT (DS D) (M (DS D)) (ret M (DS D))
  (ret_continuous M (DS D))).
-
 apply (ret_right M).
-
 apply CONT_equal.
 extensionality p.
 now destruct p.
Qed.

Lemma stateT_ret_left (D E : DCPO) (a : D)
(k : CONT D (stateT_functor E)) :
@stateT_bind D E (@stateT_ret D a) k = fonc k a.
Proof.
extensionality s.
unfold stateT_bind, stateT_ret.
now rewrite (ret_left M).
Qed.

Lemma stateT_bind_assoc (D E G : DCPO) (m : stateT_functor D)
(k : CONT D (stateT_functor E)) (h : CONT E (stateT_functor G)) :
@stateT_bind E G (@stateT_bind D E m k) h =
@stateT_bind D G m
 (@Build_CONT D (stateT_functor G)
  (fun x => @stateT_bind E G (fonc k x) h)
  (comp_is_continuous (fun m' => @stateT_bind E G m' h) (fonc k)
   (@stateT_bind_continuous_fst E G h) (cont k))).
Proof.
extensionality s.
unfold stateT_bind.
rewrite (bind_assoc M).
f_equal.
now apply CONT_equal.
Qed.

Definition stateT_monad : MONAD :=
{|
  functor := stateT_functor;
  ret := stateT_ret;
  ret_continuous := stateT_ret_continuous;
  bind := stateT_bind;
  bind_continuous_fst := stateT_bind_continuous_fst;
  bind_continuous_snd := stateT_bind_continuous_snd;
  bind_strict := stateT_bind_strict;
  ret_right := stateT_ret_right;
  ret_left := stateT_ret_left;
  bind_assoc := stateT_bind_assoc
|}.

End State.

(* arguments as before the move to DCPOs *)
Arguments stateT_bind_strict [S] [M] D [E] k.
Arguments stateT_ret_left [S] [M] D [E] a k.
Arguments unc [S] [M] D [E] k.
Arguments unc_continuous [S] [M] D [E S] Hd.
