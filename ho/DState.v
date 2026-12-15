From Stdlib Require Import FunctionalExtensionality.
From HO Require Export TreeLib.
From Logic Require Export Continuation.

Unset Implicit Arguments.

(* a value and a state, when the states form a domain *)
Definition DSt (St D : DCPO) : DCPO := PROD_DCPO D St.

(* state transformer whose states form a domain *)
Section DState.

Variable M : MONAD.
Variable St : DCPO.

Local Abbreviation DS := (DSt St).

(* a computation: a continuous function of the initial state *)
Definition dfun (D : DCPO) : CPO := CONT_CPO St (M (DS D)).

Definition dret (D : DCPO) (x : D) : dfun D :=
@Build_CONT St (M (DS D)) (fun s => ret M (DS D) (x, s))
  (comp_is_continuous (P1 := St) (P2 := DS D) (P3 := M (DS D))
     (ret M (DS D)) (fun s => (x, s)) (ret_continuous M (DS D))
     (@is_continuous_pair_snd St D x)).

Lemma dret_continuous (D : DCPO) :
is_continuous (P1 := D) (P2 := dfun D) (dret D).
Proof.
apply (fonc_enough_for_cont (A := D) (B := St) (C := M (DS D))).
apply (exp_is_continuous (P := D) (A := St) (B := M (DS D))).
intro s.
exact (comp_is_continuous (P1 := D) (P2 := DS D) (P3 := M (DS D))
  (ret M (DS D)) (fun x => (x, s)) (ret_continuous M (DS D))
  (@is_continuous_pair_fst D St s)).
Qed.

(* a continuation, as a function of the value and the state *)
Lemma unc_cont (D E : DCPO) (k : CONT D (dfun E)) :
is_continuous (P1 := DS D) (P2 := M (DS E))
  (fun p : D * St => fonc (fonc k (fst p) : CONT St (M (DS E))) (snd p)).
Proof.
apply (argwise_continuous (A := D) (B := St) (C := M (DS E))
  (fun p : D * St => fonc (fonc k (fst p) : CONT St (M (DS E))) (snd p))).
- intro x. exact (cont (fonc k x : CONT St (M (DS E)))).
- intro s.
  exact (comp_is_continuous (P1 := D) (P2 := CONT_DCPO St (M (DS E)))
    (P3 := M (DS E)) (fun f : CONT St (M (DS E)) => eval (f, s)) (fonc k)
    (eval_is_continuous_snd s) (cont k)).
Qed.

Definition unc (D E : DCPO) (k : CONT D (dfun E)) :
CONT (DS D) (M (DS E)) :=
@Build_CONT (DS D) (M (DS E))
  (fun p : D * St => fonc (fonc k (fst p) : CONT St (M (DS E))) (snd p))
  (unc_cont D E k).

Lemma unc_continuous (D E : DCPO) :
is_continuous (P1 := CONT_DCPO D (dfun E))
  (P2 := CONT_DCPO (DS D) (M (DS E))) (unc D E).
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO D (dfun E)) (B := DS D)
  (C := M (DS E))).
apply (exp_is_continuous (P := CONT_DCPO D (dfun E)) (A := D * St)
  (B := M (DS E))).
intro p.
exact (comp_is_continuous (P1 := CONT_DCPO D (dfun E))
  (P2 := CONT_DCPO St (M (DS E))) (P3 := M (DS E))
  (fun f : CONT St (M (DS E)) => eval (f, snd p))
  (fun k : CONT D (dfun E) => fonc k (fst p))
  (eval_is_continuous_snd (snd p)) (eval_is_continuous_snd (fst p))).
Qed.

Definition dbind (D E : DCPO) (m : dfun D) (k : CONT D (dfun E)) :
dfun E :=
@Build_CONT St (M (DS E))
  (fun s => bind M (DS D) (DS E) (fonc (m : CONT St (M (DS D))) s)
     (unc D E k))
  (comp_is_continuous (P1 := St) (P2 := M (DS D)) (P3 := M (DS E))
     (fun c => bind M (DS D) (DS E) c (unc D E k))
     (fonc (m : CONT St (M (DS D))))
     (bind_continuous_fst M (DS D) (DS E) (unc D E k))
     (cont (m : CONT St (M (DS D))))).

Lemma dbind_continuous_fst (D E : DCPO) (k : CONT D (dfun E)) :
is_continuous (P1 := dfun D) (P2 := dfun E) (fun m => dbind D E m k).
Proof.
apply (fonc_enough_for_cont (A := dfun D) (B := St) (C := M (DS E))).
apply (exp_is_continuous (P := dfun D) (A := St) (B := M (DS E))).
intro s.
exact (comp_is_continuous (P1 := dfun D) (P2 := M (DS D)) (P3 := M (DS E))
  (fun c => bind M (DS D) (DS E) c (unc D E k))
  (fun m : CONT St (M (DS D)) => eval (m, s))
  (bind_continuous_fst M (DS D) (DS E) (unc D E k))
  (eval_is_continuous_snd s)).
Qed.

Lemma dbind_continuous_snd (D E : DCPO) (m : dfun D) :
is_continuous (P1 := CONT_DCPO D (dfun E)) (P2 := dfun E)
  (fun k => dbind D E m k).
Proof.
apply (fonc_enough_for_cont (A := CONT_DCPO D (dfun E)) (B := St)
  (C := M (DS E))).
apply (exp_is_continuous (P := CONT_DCPO D (dfun E)) (A := St)
  (B := M (DS E))).
intro s.
exact (comp_is_continuous (P1 := CONT_DCPO D (dfun E))
  (P2 := CONT_DCPO (DS D) (M (DS E))) (P3 := M (DS E))
  (fun c => bind M (DS D) (DS E) (fonc (m : CONT St (M (DS D))) s) c)
  (unc D E)
  (bind_continuous_snd M (DS D) (DS E) (fonc (m : CONT St (M (DS D))) s))
  (unc_continuous D E)).
Qed.

Lemma dbind_strict (D E : DCPO) (k : CONT D (dfun E)) :
dbind D E (bot (c := dfun D)) k = bot.
Proof.
apply CONT_equal. extensionality s.
exact (Monad.Monad.bind_strict M (DS D) (DS E) (unc D E k)).
Qed.

Lemma dret_right (D : DCPO) (m : dfun D) :
dbind D D m (@Build_CONT D (dfun D) (dret D) (dret_continuous D)) = m.
Proof.
apply CONT_equal. extensionality s.
assert (E : unc D D (@Build_CONT D (dfun D) (dret D) (dret_continuous D)) =
  @Build_CONT (DS D) (M (DS D)) (ret M (DS D)) (ret_continuous M (DS D))).
{ apply CONT_equal. extensionality p. now destruct p. }
change (bind M (DS D) (DS D) (fonc (m : CONT St (M (DS D))) s)
  (unc D D (@Build_CONT D (dfun D) (dret D) (dret_continuous D))) =
  fonc (m : CONT St (M (DS D))) s).
rewrite E. apply Monad.Monad.ret_right.
Qed.

Lemma dret_left (D E : DCPO) (x : D) (k : CONT D (dfun E)) :
dbind D E (dret D x) k = fonc k x.
Proof.
apply CONT_equal. extensionality s.
change (bind M (DS D) (DS E) (ret M (DS D) (x, s)) (unc D E k) =
  fonc (fonc k x : CONT St (M (DS E))) s).
rewrite Monad.Monad.ret_left. reflexivity.
Qed.

Lemma dbind_assoc (D E G : DCPO) (m : dfun D)
(k : CONT D (dfun E)) (h : CONT E (dfun G)) :
dbind E G (dbind D E m k) h =
dbind D G m
  (@Build_CONT D (dfun G) (fun x => dbind E G (fonc k x) h)
    (comp_is_continuous (fun m' => dbind E G m' h) (fonc k)
      (dbind_continuous_fst E G h) (cont k))).
Proof.
apply CONT_equal. extensionality s.
change (bind M (DS E) (DS G)
  (bind M (DS D) (DS E) (fonc (m : CONT St (M (DS D))) s) (unc D E k))
  (unc E G h) =
  bind M (DS D) (DS G) (fonc (m : CONT St (M (DS D))) s)
  (unc D G (@Build_CONT D (dfun G) (fun x => dbind E G (fonc k x) h)
    (comp_is_continuous (fun m' => dbind E G m' h) (fonc k)
      (dbind_continuous_fst E G h) (cont k))))).
rewrite Monad.Monad.bind_assoc.
f_equal. apply CONT_equal. extensionality p. now destruct p.
Qed.

Definition DSM : MONAD :=
{| functor := dfun;
   ret := dret;
   ret_continuous := dret_continuous;
   bind := dbind;
   bind_continuous_fst := dbind_continuous_fst;
   bind_continuous_snd := dbind_continuous_snd;
   bind_strict := dbind_strict;
   ret_right := dret_right;
   ret_left := dret_left;
   bind_assoc := dbind_assoc |}.

End DState.

(* the state and continuation monad, states in a domain *)
Definition DSN (V : CPO) (St : DCPO) : MONAD :=
DSM (N V) St.

(* reading and writing the state, in the state transformer *)
Section StateOps.

Variable M : MONAD.
Variable St : DCPO.

Local Abbreviation DS := (fun D : DCPO => PROD_DCPO D St).
Local Abbreviation SM := (DSM M St).

Definition dget : SM St :=
@Build_CONT St (M (DS St)) (fun s => ret M (DS St) (s, s))
  (comp_is_continuous (P1 := St) (P2 := DS St) (P3 := M (DS St))
     (ret M (DS St)) (fun s => (s, s)) (ret_continuous M (DS St))
     (pairing_is_continuous St St St (fun s => s) (fun s => s)
        (id_is_continuous (P := St)) (id_is_continuous (P := St)))).

Definition dput (s' : St) : SM HO.TreeLib.U :=
@Build_CONT St (M (DS HO.TreeLib.U)) (fun _ => ret M (DS HO.TreeLib.U) (tt, s'))
  (cst_is_continuous (P1 := St) (P2 := M (DS HO.TreeLib.U))
     (ret M (DS HO.TreeLib.U) (tt, s'))).

End StateOps.

(* a set of states: every function of the state is continuous *)
Section SetStates.

Variable M : MONAD.
Variable S : Type.

Local Abbreviation St := (discrete_DCPO S).
Local Abbreviation DS := (fun D : DCPO => PROD_DCPO D St).
Local Abbreviation SM := (DSM M St).

Definition toSet (D : DCPO) (m : S -> M (DS D)) : SM D :=
@Build_CONT St (M (DS D)) m (from_discrete_cont m).

Definition ofSet (D : DCPO) (m : SM D) : S -> M (DS D) :=
fun s => fonc (m : CONT St (M (DS D))) s.

Lemma ofSet_toSet (D : DCPO) (m : S -> M (DS D)) : ofSet D (toSet D m) = m.
Proof.
reflexivity.
Qed.

Lemma toSet_ofSet (D : DCPO) (m : SM D) : toSet D (ofSet D m) = m.
Proof.
now apply CONT_equal.
Qed.

(* the order is pointwise *)
Lemma toSet_le (D : DCPO) (m m' : S -> M (DS D)) :
(forall s, m s <= m' s) -> toSet D m <= toSet D m'.
Proof.
intros H s. exact (H s).
Qed.

Lemma toSet_le_rev (D : DCPO) (m m' : S -> M (DS D)) :
toSet D m <= toSet D m' -> forall s, m s <= m' s.
Proof.
intros H s. exact (H s).
Qed.

(* return and bind are those of the usual state transformer *)
Lemma ofSet_ret (D : DCPO) (x : D) (s : S) :
ofSet D (ret SM D x) s = ret M (DS D) (x, s).
Proof.
reflexivity.
Qed.

Lemma ofSet_bind (D E : DCPO) (m : SM D) (k : CONT D (SM E)) (s : S) :
ofSet E (bind SM D E m k) s =
bind M (DS D) (DS E) (ofSet D m s) (unc M St D E k).
Proof.
reflexivity.
Qed.

Lemma unc_apply (D E : DCPO) (k : CONT D (SM E)) (x : D) (s : S) :
fonc (unc M St D E k) (x, s) = ofSet E (fonc k x) s.
Proof.
reflexivity.
Qed.

End SetStates.
