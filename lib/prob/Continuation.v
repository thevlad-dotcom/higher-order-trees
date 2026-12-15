From Stdlib Require Import FunctionalExtensionality.
From Domain Require Export FunSpace Cont ProdCont.
From Monad Require Export Monad.

Set Implicit Arguments.

Section Continuation.

(* observations: a CPO *)
Variable V : CPO.

(* continuous functions from continuous functions D -> V to V *)
Definition cont_functor (D : DCPO) : CPO := CONT2_CPO D V.

Definition QD (D : DCPO) : DCPO := CONT_DCPO D V.

Lemma cont_ret_cont (D : DCPO) (x : D) :
is_continuous (P1 := QD D) (P2 := V) (fun q : CONT D V => fonc q x).
Proof.
exact (@eval_is_continuous_snd D V x).
Qed.

Definition cont_ret (D : DCPO) (x : D) : cont_functor D :=
@Build_CONT (QD D) V (fun q : CONT D V => fonc q x) (@cont_ret_cont D x).

Lemma cont_ret_continuous (D : DCPO) :
is_continuous (P1 := D) (P2 := cont_functor D) (@cont_ret D).
Proof.
apply (@fonc_enough_for_cont D (QD D) V).
apply (@exp_is_continuous D (CONT D V) V).
intro q.
exact (cont q).
Qed.

(* the postcondition passed to m by bind *)
Lemma inner_cont (D E : DCPO) (k : CONT D (cont_functor E))
(q : CONT E V) :
is_continuous (P1 := D) (P2 := V)
 (fun x => fonc (fonc k x : CONT (QD E) V) q).
Proof.
exact (@comp_is_continuous D (CONT_DCPO (QD E) V) V
 (fun c : CONT (QD E) V => eval (c, q)) (fonc k)
 (@eval_is_continuous_snd (QD E) V q) (cont k)).
Qed.

Definition inner (D E : DCPO) (k : CONT D (cont_functor E))
(q : CONT E V) : CONT D V :=
@Build_CONT D V (fun x => fonc (fonc k x : CONT (QD E) V) q)
 (@inner_cont D E k q).

Lemma inner_continuous (D E : DCPO) (k : CONT D (cont_functor E)) :
is_continuous (P1 := QD E) (P2 := QD D) (@inner D E k).
Proof.
apply (@fonc_enough_for_cont (QD E) D V).
apply (@exp_is_continuous (QD E) D V).
intro x.
exact (cont (fonc k x : CONT (QD E) V)).
Qed.

Definition cont_bind (D E : DCPO) (m : cont_functor D)
(k : CONT D (cont_functor E)) : cont_functor E :=
@Build_CONT (QD E) V
 (fun q : CONT E V => fonc (m : CONT (QD D) V) (@inner D E k q))
 (@comp_is_continuous (QD E) (QD D) V
  (fonc (m : CONT (QD D) V)) (@inner D E k)
  (cont (m : CONT (QD D) V)) (@inner_continuous D E k)).

Lemma cont_bind_continuous_fst (D E : DCPO)
(k : CONT D (cont_functor E)) :
is_continuous (P1 := cont_functor D) (P2 := cont_functor E)
 (fun m => @cont_bind D E m k).
Proof.
apply (@fonc_enough_for_cont (cont_functor D) (QD E) V).
apply (@exp_is_continuous (cont_functor D) (CONT E V) V).
intro q.
exact (@eval_is_continuous_snd (QD D) V (@inner D E k q)).
Qed.

Lemma inner_continuous_fst (D E : DCPO) (q : CONT E V) :
is_continuous (P1 := CONT_DCPO D (cont_functor E)) (P2 := QD D)
 (fun k => @inner D E k q).
Proof.
apply (@fonc_enough_for_cont (CONT_DCPO D (cont_functor E)) D V).
apply (@exp_is_continuous (CONT_DCPO D (cont_functor E)) D V).
intro x.
exact (@comp_is_continuous (CONT_DCPO D (cont_functor E))
 (CONT_DCPO (QD E) V) V
 (fun c : CONT (QD E) V => eval (c, q))
 (fun k : CONT D (cont_functor E) => fonc k x)
 (@eval_is_continuous_snd (QD E) V q)
 (@eval_is_continuous_snd D (cont_functor E) x)).
Qed.

Lemma cont_bind_continuous_snd (D E : DCPO) (m : cont_functor D) :
is_continuous (P1 := CONT_DCPO D (cont_functor E))
 (P2 := cont_functor E) (fun k => @cont_bind D E m k).
Proof.
apply (@fonc_enough_for_cont (CONT_DCPO D (cont_functor E)) (QD E) V).
apply (@exp_is_continuous (CONT_DCPO D (cont_functor E))
 (CONT E V) V).
intro q.
exact (@comp_is_continuous (CONT_DCPO D (cont_functor E)) (QD D) V
 (fonc (m : CONT (QD D) V)) (fun k => @inner D E k q)
 (cont (m : CONT (QD D) V)) (@inner_continuous_fst D E q)).
Qed.

Lemma cont_bind_strict (D E : DCPO) (k : CONT D (cont_functor E)) :
@cont_bind D E (bot (c := cont_functor D)) k = bot.
Proof.
now apply CONT_equal.
Qed.

Lemma cont_ret_right (D : DCPO) (m : cont_functor D) :
@cont_bind D D m
 (@Build_CONT D (cont_functor D) (@cont_ret D)
  (cont_ret_continuous D)) = m.
Proof.
apply CONT_equal.
extensionality q.
cbn.
f_equal.
now apply CONT_equal.
Qed.

Lemma cont_ret_left (D E : DCPO) (a : D)
(k : CONT D (cont_functor E)) :
@cont_bind D E (@cont_ret D a) k = fonc k a.
Proof.
now apply CONT_equal.
Qed.

Lemma cont_bind_assoc (D E G : DCPO) (m : cont_functor D)
(k : CONT D (cont_functor E)) (h : CONT E (cont_functor G)) :
@cont_bind E G (@cont_bind D E m k) h =
@cont_bind D G m
 (@Build_CONT D (cont_functor G)
  (fun x => @cont_bind E G (fonc k x) h)
  (comp_is_continuous (fun m' => @cont_bind E G m' h) (fonc k)
   (@cont_bind_continuous_fst E G h) (cont k))).
Proof.
apply CONT_equal.
extensionality q.
cbn.
f_equal.
now apply CONT_equal.
Qed.

Definition cont_monad : MONAD :=
{|
  functor := cont_functor;
  ret := cont_ret;
  ret_continuous := cont_ret_continuous;
  bind := cont_bind;
  bind_continuous_fst := cont_bind_continuous_fst;
  bind_continuous_snd := cont_bind_continuous_snd;
  bind_strict := cont_bind_strict;
  ret_right := cont_ret_right;
  ret_left := cont_ret_left;
  bind_assoc := cont_bind_assoc
|}.

(* the escape computation of q at d ignores its continuation *)
Definition cont_esc1 (D E : DCPO) (q : CONT D V) (d : D) : cont_functor E :=
@Build_CONT (QD E) V (fun _ : CONT E V => fonc q d)
 (@cst_is_continuous (QD E) V (fonc q d)).

Lemma cont_esc1_continuous (D E : DCPO) (q : CONT D V) :
is_continuous (P1 := D) (P2 := cont_functor E) (@cont_esc1 D E q).
Proof.
apply (@fonc_enough_for_cont D (QD E) V).
apply (@exp_is_continuous D (CONT E V) V).
intro q'.
exact (cont q).
Qed.

Definition cont_esc (D E : DCPO) (q : CONT D V) : CONT D (cont_functor E) :=
@Build_CONT D (cont_functor E) (@cont_esc1 D E q)
 (@cont_esc1_continuous D E q).

Lemma cont_esc_continuous (D E : DCPO) :
is_continuous (P1 := QD D) (P2 := CONT_DCPO D (cont_functor E))
 (@cont_esc D E).
Proof.
apply (@fonc_enough_for_cont (QD D) D (cont_functor E)).
apply (@exp_is_continuous (QD D) D (cont_functor E)).
intro d.
apply (@fonc_enough_for_cont (QD D) (QD E) V).
apply (@exp_is_continuous (QD D) (CONT E V) V).
intro q'.
exact (@eval_is_continuous_snd D V d).
Qed.

(* call/cc: F receives the escape computation of the current continuation *)
Lemma cont_callcc_cont (D E : DCPO)
(F : CONT (CONT_DCPO D (cont_functor E)) (cont_functor D)) :
is_continuous (P1 := QD D) (P2 := V)
 (fun q : CONT D V =>
  fonc (fonc F (@cont_esc D E q) : CONT (QD D) V) q).
Proof.
exact (@comp_is_continuous (QD D)
 (PROD_DCPO (CONT_DCPO (QD D) V) (QD D)) V
 eval
 (fun q : CONT D V => (fonc F (@cont_esc D E q) : CONT (QD D) V, q))
 (@eval_is_continuous (QD D) V)
 (@pairing_is_continuous (QD D) (CONT_DCPO (QD D) V) (QD D)
  (fun q : CONT D V => (fonc F (@cont_esc D E q) : CONT (QD D) V))
  (fun q : CONT D V => q)
  (@comp_is_continuous (QD D) (CONT_DCPO D (cont_functor E))
   (cont_functor D) (fonc F) (@cont_esc D E) (cont F)
   (@cont_esc_continuous D E))
  (@id_is_continuous (QD D)))).
Qed.

Definition cont_callcc (D E : DCPO)
(F : CONT (CONT_DCPO D (cont_functor E)) (cont_functor D)) :
cont_functor D :=
@Build_CONT (QD D) V
 (fun q : CONT D V =>
  fonc (fonc F (@cont_esc D E q) : CONT (QD D) V) q)
 (@cont_callcc_cont D E F).

(* an escape computation, once called, gives the answer of its continuation *)
Lemma cont_esc_at (D E : DCPO) (q : CONT D V) (d : D) (q' : CONT E V) :
fonc (fonc (@cont_esc D E q) d : CONT (QD E) V) q' = fonc q d.
Proof.
reflexivity.
Qed.

Lemma cont_callcc_at (D E : DCPO)
(F : CONT (CONT_DCPO D (cont_functor E)) (cont_functor D))
(q : CONT D V) :
fonc (@cont_callcc D E F : CONT (QD D) V) q =
fonc (fonc F (@cont_esc D E q) : CONT (QD D) V) q.
Proof.
reflexivity.
Qed.

End Continuation.

(* arguments as before the move to DCPOs *)
Arguments cont_bind_strict [V] D [E] k.
Arguments cont_esc V D E q : assert.
Arguments cont_esc1 V D E q d : assert.
Arguments cont_esc1_continuous V D E q [S] Hd.
Arguments cont_esc_at V D E q d q' : assert.
Arguments cont_ret_left [V] D [E] a k.
Arguments inner [V] D [E] k q.
Arguments inner_cont [V] D [E] k q [S] Hd.
Arguments inner_continuous [V] D [E] k [S] Hd.
Arguments inner_continuous_fst [V] D [E] q [S] Hd.
