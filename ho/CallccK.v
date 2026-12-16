(* Call/cc whose body receives the continuation, in the continuation monad. *)
From Stdlib Require Import FunctionalExtensionality.
From Domain Require Import DCPO CPO Cont ProdCont.
From Prob Require Import Continuation.
From HO Require Import TreeLib HOCommon.

(* abort v results v, whatever its continuation *)
Definition abortC (D : DCPO) (V : CPO) : CONT V (cont_functor V D) :=
  Build_CONT V (cont_functor V D) (cstC (CONT_DCPO D V) V)
    (cstC_continuous (CONT_DCPO D V) V).

(* the escape with the continuation k: d |-> abort (k d) *)
Definition abortk (D : DCPO) (V : CPO) (k : CONT D V) : CONT D (cont_functor V D) :=
  ccomp (abortC D V) k.

(* the body k |-> m >>= abortk k *)
Definition esc_bodyk (D : DCPO) (V : CPO) (m : cont_functor V D)
  : CONT (CONT_DCPO D V) (cont_functor V D) :=
  Build_CONT (CONT_DCPO D V) (cont_functor V D)
    (fun k => cont_bind m (abortk D V k))
    (comp_is_continuous (P1 := CONT_DCPO D V) (P2 := CONT_DCPO D (cont_functor V D))
       (P3 := cont_functor V D) (fun g => cont_bind m g) (abortk D V)
       (cont_bind_continuous_snd m)
       (ccomp_continuous_arg D V (cont_functor V D) (abortC D V))).

(* the standard one: F k k *)
Lemma cont_callcck_cont (D : DCPO) (V : CPO)
  (F : CONT (CONT_DCPO D V) (cont_functor V D)) :
  is_continuous (P1 := CONT_DCPO D V) (P2 := V)
    (fun k : CONT D V => fonc (fonc F k : CONT (CONT_DCPO D V) V) k).
Proof.
  exact (comp_is_continuous (P1 := CONT_DCPO D V)
    (P2 := PROD_DCPO (CONT_DCPO (CONT_DCPO D V) V) (CONT_DCPO D V)) (P3 := V)
    Cont.eval (fun k : CONT D V => (fonc F k : CONT (CONT_DCPO D V) V, k))
    (@eval_is_continuous (CONT_DCPO D V) V)
    (pairing_is_continuous (CONT_DCPO D V) (CONT_DCPO (CONT_DCPO D V) V) (CONT_DCPO D V)
       (fun k : CONT D V => (fonc F k : CONT (CONT_DCPO D V) V)) (fun k => k)
       (cont F) (@id_is_continuous (CONT_DCPO D V)))).
Qed.

Definition cont_callcck (D : DCPO) (V : CPO)
  (F : CONT (CONT_DCPO D V) (cont_functor V D)) : cont_functor V D :=
  Build_CONT (CONT_DCPO D V) V
    (fun k : CONT D V => fonc (fonc F k : CONT (CONT_DCPO D V) V) k)
    (cont_callcck_cont D V F).

(* first law: a body that ignores k is unchanged *)
Lemma cont_callcck_const (D : DCPO) (V : CPO) (m : cont_functor V D) :
  cont_callcck D V (Build_CONT (CONT_DCPO D V) (cont_functor V D)
    (fun _ => m) (cst_is_continuous m)) = m.
Proof.
  apply (CONT_equal (A := CONT_DCPO D V) (B := V)). reflexivity.
Qed.

(* second law: a body that ends by escaping is unchanged *)
Lemma cont_callcck_esc (D : DCPO) (V : CPO) (m : cont_functor V D) :
  cont_callcck D V (esc_bodyk D V m) = m.
Proof.
  apply (CONT_equal (A := CONT_DCPO D V) (B := V)).
  extensionality k. cbn. f_equal.
  apply (CONT_equal (A := D) (B := V)). reflexivity.
Qed.

(* bind after a abort is the abort *)
Lemma cont_abort_bind (D E : DCPO) (V : CPO) (o : V)
  (g : CONT D (cont_functor V E)) :
  cont_bind (fonc (abortC D V) o) g = fonc (abortC E V) o.
Proof.
  apply (CONT_equal (A := CONT_DCPO E V) (B := V)). reflexivity.
Qed.

(* the body k |-> abort (k d) >>= g *)
Definition abort_bodyk (D E : DCPO) (V : CPO) (d : D)
  (g : CONT E (cont_functor V D))
  : CONT (CONT_DCPO D V) (cont_functor V D) :=
  Build_CONT (CONT_DCPO D V) (cont_functor V D)
    (fun k => cont_bind (fonc (abortC E V) (fonc k d)) g)
    (comp_is_continuous (P1 := CONT_DCPO D V) (P2 := cont_functor V E)
       (P3 := cont_functor V D) (fun x => cont_bind x g)
       (fun k : CONT D V => fonc (abortC E V) (fonc k d))
       (cont_bind_continuous_fst g)
       (comp_is_continuous (P1 := CONT_DCPO D V) (P2 := V)
          (P3 := cont_functor V E) (fonc (abortC E V))
          (fun k : CONT D V => fonc k d) (cont (abortC E V))
          (@eval_is_continuous_snd D V d))).

(* a body that aborts with k d: call/cc returns d *)
Lemma cont_callcck_abort (D E : DCPO) (V : CPO) (d : D)
  (g : CONT E (cont_functor V D)) :
  cont_callcck D V (abort_bodyk D E V d g) = cont_ret V D d.
Proof.
  apply (CONT_equal (A := CONT_DCPO D V) (B := V)). reflexivity.
Qed.

(* the body k |-> G (escape of k) *)
Definition esc_argk (D E : DCPO) (V : CPO)
  (G : CONT (CONT_DCPO D (cont_functor V E)) (cont_functor V D))
  : CONT (CONT_DCPO D V) (cont_functor V D) :=
  Build_CONT (CONT_DCPO D V) (cont_functor V D)
    (fun k => fonc G (@cont_esc V D E k))
    (comp_is_continuous (P1 := CONT_DCPO D V)
       (P2 := CONT_DCPO D (cont_functor V E)) (P3 := cont_functor V D)
       (fonc G) (@cont_esc V D E) (cont G) (@cont_esc_continuous V D E)).

(* call/cc with escape functions, from call/cc with continuations *)
Lemma cont_callcc_from_callcck (D E : DCPO) (V : CPO)
  (G : CONT (CONT_DCPO D (cont_functor V E)) (cont_functor V D)) :
  @cont_callcc V D E G = cont_callcck D V (esc_argk D E V G).
Proof.
  apply (CONT_equal (A := CONT_DCPO D V) (B := V)). reflexivity.
Qed.

(* the continuation of an escape function: d |-> e d (cst bot) *)
Definition contk_of1 (D E : DCPO) (V : CPO)
  (e : CONT D (cont_functor V E)) : CONT D V :=
  Build_CONT D V
    (fun d => fonc (fonc e d : CONT (CONT_DCPO E V) V) (cstC E V bot))
    (comp_is_continuous (P1 := D) (P2 := cont_functor V E) (P3 := V)
       (fun m : CONT (CONT_DCPO E V) V => fonc m (cstC E V bot))
       (fonc e) (@eval_is_continuous_snd (CONT_DCPO E V) V (cstC E V bot))
       (cont e)).

Lemma contk_of1_continuous (D E : DCPO) (V : CPO) :
  is_continuous (P1 := CONT_DCPO D (cont_functor V E))
    (P2 := CONT_DCPO D V) (contk_of1 D E V).
Proof.
  apply (@fonc_enough_for_cont (CONT_DCPO D (cont_functor V E)) D V).
  apply (@exp_is_continuous (CONT_DCPO D (cont_functor V E)) D V).
  intro d.
  exact (comp_is_continuous (P1 := CONT_DCPO D (cont_functor V E))
    (P2 := cont_functor V E) (P3 := V)
    (fun m : CONT (CONT_DCPO E V) V => fonc m (cstC E V bot))
    (fun e : CONT D (cont_functor V E) => fonc e d)
    (@eval_is_continuous_snd (CONT_DCPO E V) V (cstC E V bot))
    (@eval_is_continuous_snd D (cont_functor V E) d)).
Qed.

(* the escape function of k has continuation k *)
Lemma contk_of1_esc (D E : DCPO) (V : CPO) (k : CONT D V) :
  contk_of1 D E V (@cont_esc V D E k) = k.
Proof.
  apply (CONT_equal (A := D) (B := V)). reflexivity.
Qed.

(* the body e |-> F (continuation of e) *)
Definition contk_arg (D E : DCPO) (V : CPO)
  (F : CONT (CONT_DCPO D V) (cont_functor V D))
  : CONT (CONT_DCPO D (cont_functor V E)) (cont_functor V D) :=
  Build_CONT (CONT_DCPO D (cont_functor V E)) (cont_functor V D)
    (fun e => fonc F (contk_of1 D E V e))
    (comp_is_continuous (P1 := CONT_DCPO D (cont_functor V E))
       (P2 := CONT_DCPO D V) (P3 := cont_functor V D)
       (fonc F) (contk_of1 D E V) (cont F) (contk_of1_continuous D E V)).

(* call/cc with continuations, from call/cc with escape functions *)
Lemma cont_callcck_from_callcc (D E : DCPO) (V : CPO)
  (F : CONT (CONT_DCPO D V) (cont_functor V D)) :
  cont_callcck D V F = @cont_callcc V D E (contk_arg D E V F).
Proof.
  apply (CONT_equal (A := CONT_DCPO D V) (B := V)).
  apply functional_extensionality. intro k. cbn.
  rewrite (contk_of1_esc D E V k). reflexivity.
Qed.

(* call/cc is continuous in its argument *)
Lemma cont_callcck_continuous (D : DCPO) (V : CPO) :
is_continuous (P1 := CONT_DCPO (CONT_DCPO D V) (cont_functor V D))
  (P2 := cont_functor V D) (cont_callcck D V).
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO (CONT_DCPO D V) (cont_functor V D))
  (B := CONT_DCPO D V) (C := V)).
apply (exp_is_continuous (P := CONT_DCPO (CONT_DCPO D V) (cont_functor V D))
  (A := CONT_DCPO D V) (B := V)).
intro k.
exact (comp_is_continuous (P1 := CONT_DCPO (CONT_DCPO D V) (cont_functor V D))
  (P2 := CONT_DCPO (CONT_DCPO D V) V) (P3 := V)
  (fun y : CONT (CONT_DCPO D V) V => fonc y k)
  (fun F : CONT (CONT_DCPO D V) (cont_functor V D) => fonc F k)
  (eval_at_continuous (CONT_DCPO D V) V k)
  (eval_at_continuous (CONT_DCPO D V) (cont_functor V D) k)).
Qed.

(* call/cc is a computation of the continuation monad with results Cont_V D *)
Definition callcc_elem (D : DCPO) (V : CPO) :
  cont_functor (cont_functor V D) (CONT_DCPO D V) :=
Build_CONT (CONT_DCPO (CONT_DCPO D V) (cont_functor V D)) (cont_functor V D)
  (cont_callcck D V) (cont_callcck_continuous D V).
