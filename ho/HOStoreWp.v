From Stdlib Require Import FunctionalExtensionality Lra Reals.
From HO Require Export HOStore Cost StateWp.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* the store study by the logic, the store being the state *)
Section StoreWp.

Variable V : CPO.
(* the effect of a print on the values *)
Variable printV : V -> V.
Hypothesis print_cont : is_continuous (P1 := V) (P2 := V) printV.
Variable D : DCPO.

Local Abbreviation stGLp := (stGL par_adm).
Local Abbreviation stGBp := (stGB par_adm).
Local Abbreviation SA := (sname + oop)%type.
Local Abbreviation GL := (GL12 sname oop stGLp ouGL).
Local Abbreviation GB := (GB12 sname oop stGBp ouGB).
Local Abbreviation TP := (T12 sname oop stGLp stGBp ouGL ouGB D).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB D).
Local Abbreviation PR := (Compat.itree ST D).
Local Abbreviation LT := (GSL SA GL TP).
Local Abbreviation BT := (GSB SA GB TP).
Local Abbreviation LabS := (Lab SA LT D).
Local Abbreviation PosS := (Pos SA BT).
Local Abbreviation pos := (sg SA (fun a => BT a)).
Local Abbreviation toT := (gof_tree SA GL GB D).
Local Abbreviation ofT := (gas_tree SA GL GB D).
Local Abbreviation toTC := (gfoldTC SA GL GB D).
Local Abbreviation ofTC := (gunfoldTC SA GL GB D).
Local Abbreviation SM := (DSN V TT).
Local Abbreviation DS := (DSt TT).
Local Abbreviation NM := (Logic.Continuation.N V).

(* a print applies printV, the state unchanged *)
Lemma print_cont_Q (s : TT) :
is_continuous (P1 := QD V (DS U)) (P2 := V)
  (fun Q : CONT (DS U) V => printV (fonc Q (tt, s))).
Proof.
exact (comp_is_continuous (P1 := QD V (DS U)) (P2 := V) (P3 := V) printV
  (fun Q : CONT (DS U) V => fonc Q (tt, s)) print_cont
  (eval_at_continuous (DS U) V (tt, s))).
Qed.

Definition printN (s : TT) : NM (DS U) :=
@Build_CONT (QD V (DS U)) V (fun Q : CONT (DS U) V => printV (fonc Q (tt, s)))
  (print_cont_Q s).

Lemma printN_continuous : is_continuous (P1 := TT) (P2 := NM (DS U)) printN.
Proof.
apply (fonc_enough_for_cont (A := TT) (B := QD V (DS U)) (C := V)).
apply (exp_is_continuous (P := TT) (A := CONT (DS U) V) (B := V)).
intro Q.
exact (comp_is_continuous (P1 := TT) (P2 := V) (P3 := V) printV
  (fun s : TT => fonc Q (tt, s)) print_cont
  (comp_is_continuous (P1 := TT) (P2 := DS U) (P3 := V) (fonc Q)
     (fun s => (tt, s)) (cont Q) (@is_continuous_pair_snd TT U tt))).
Qed.

Definition printM : SM U := @Build_CONT TT (NM (DS U)) printN printN_continuous.

(* the store: the generic effects of State, Get returns the store, Put replaces it *)
Definition st_opM (a : sname) :
CONT (LT (inl a)) (DSN V TT (BT (inl a))) :=
sdop V par_adm TP a.

(* output *)
Definition ou_opM (a : oop) :
CONT (LT (inr a)) (DSN V TT (BT (inr a))) :=
match a as a' return CONT (LT (inr a')) (DSN V TT (BT (inr a'))) with
| OPrint => cstC (discrete_DCPO nat) (SM U) printM
end.

(* the pair of the two interpretations *)
Definition st_op : forall a : SA, CONT (LT a) (DSN V TT (BT a)) :=
sum_hd sname oop stGLp stGBp ouGL ouGB D (DSN V TT) st_opM ou_opM.

(* weakest precondition of a program, from a store *)
Definition wpS (m : PR) (Q : CONT (DS D) V) (s : TT) : V :=
dowp V TT SA LT BT st_op D m Q s.

Lemma wpS_put (p : TT) (m : PR) (Q : CONT (DS D) V) (s : TT) :
wpS (putK D p m) Q s = wpS m Q p.
Proof.
unfold wpS, putK.
exact (dowp_vis V TT SA LT BT st_op D (inl Put) p (cstC U PR m) Q s).
Qed.

Lemma wpS_get (k : CONT TT PR) (Q : CONT (DS D) V) (s : TT) :
wpS (getK D k) Q s = wpS (fonc k s) Q s.
Proof.
unfold wpS, getK.
exact (dowp_vis V TT SA LT BT st_op D (inl Get) tt k Q s).
Qed.

Lemma wpS_print (n : nat) (m : PR) (Q : CONT (DS D) V) (s : TT) :
wpS (printK D n m) Q s = printV (wpS m Q s).
Proof.
unfold wpS, printK.
exact (dowp_vis V TT SA LT BT st_op D (inr OPrint) n (cstC U PR m) Q s).
Qed.

(* storing q and running the stored program is running q from q *)
Theorem wp_put_run_stored (q s : TT) (Q : CONT (DS D) V) :
wpS (putK D q (run_stored D)) Q s =
wpS (ofT q) Q q.
Proof.
rewrite wpS_put. unfold run_stored. rewrite wpS_get. reflexivity.
Qed.

(* Landin's knot gives the least value *)
Local Abbreviation DSNBD := (functor (DSN V TT) D).
Local Abbreviation TC := (PR).
Local Abbreviation YC := (DSNBD).
Local Abbreviation GA := (ga SA LT BT (DSN V TT) st_op D D
  (retM (DSN V TT) D)).
Local Abbreviation FS := (fold_step SA LT BT D DSNBD GA
  (ga_cont_k SA LT BT (DSN V TT) st_op D D (retM (DSN V TT) D))
  (ga_cont_l SA LT BT (DSN V TT) st_op D D (retM (DSN V TT) D))).

Local Abbreviation evalQ := (fun (phi : CONT PR DSNBD) (Q : CONT (DS D) V) =>
  fonc (fonc (fonc phi (run_stored D) : CONT TT (NM (DS D))) (loop D)
    : CONT (QD V (DS D)) V) Q).

Lemma knot_step_wp (Q : CONT (DS D) V) (it : CONT PR DSNBD) :
evalQ it Q = bot -> evalQ (FS it) Q = bot.
Proof.
intro IH.
change (fonc (fonc (step_fun SA LT BT D DSNBD GA it (run_stored D)
  : CONT TT (NM (DS D))) (loop D) : CONT (QD V (DS D)) V) Q = bot).
unfold step_fun, gs. cbn [fst snd].
unfold run_stored, getK.
rewrite (rootS D (inl Get) tt ofTC).
change (fonc (fonc (fonc it
  (Kid SA LT BT D
     (impureC ST D (inl Get) tt ofTC) (pos (inl Get) (loop D)))
  : CONT TT (NM (DS D))) (loop D) : CONT (QD V (DS D)) V) Q = bot).
rewrite (kidS D (inl Get) tt ofTC (loop D)).
rewrite (as_tree_loop D). exact IH.
Qed.

Theorem wp_loop (Q : CONT (DS D) V) : wpS (run_stored D) Q (loop D) = bot.
Proof.
assert (HF : is_continuous (P1 := CONT_DCPO PR DSNBD) (P2 := V)
  (fun phi => evalQ phi Q)).
{ exact (comp_is_continuous (P1 := CONT_DCPO PR DSNBD)
    (P2 := CONT_DCPO (QD V (DS D)) V) (P3 := V)
    (fun c : CONT (QD V (DS D)) V => fonc c Q)
    (fun phi : CONT PR DSNBD =>
       fonc (fonc phi (run_stored D) : CONT TT (NM (DS D))) (loop D))
    (eval_at_continuous (QD V (DS D)) V Q)
    (comp_is_continuous (P1 := CONT_DCPO PR DSNBD)
       (P2 := CONT_DCPO TT (NM (DS D))) (P3 := CONT_DCPO (QD V (DS D)) V)
       (fun y : CONT TT (NM (DS D)) => fonc y (loop D))
       (fun phi : CONT PR DSNBD => fonc phi (run_stored D))
       (eval_at_continuous TT (NM (DS D)) (loop D))
       (eval_at_continuous PR DSNBD (run_stored D)))). }
change (evalQ (ffix (X := CONT_CPO TC YC) FS) Q = bot).
apply (ffix_ind (X := CONT_CPO TC YC) FS (fun phi => evalQ phi Q = bot)).
- apply continuous_implies_monotonic. apply fold_step_continuous.
- exact (admissible_eq_bot (X := CONT_DCPO PR DSNBD) (Y := V) _ HF).
- reflexivity.
- exact (knot_step_wp Q).
Qed.

Theorem wp_knot (Q : CONT (DS D) V) (s : TT) : wpS (knot D) Q s = bot.
Proof.
unfold knot. rewrite wpS_put. exact (wp_loop Q).
Qed.

(* Landin's knot with a print at each round *)
Lemma ploop_body_cont :
is_continuous (P1 := TT) (P2 := PR)
  (fun p : TT => printK D 0 (ofT p)).
Proof.
exact (comp_is_continuous (P1 := TT) (P2 := PR) (P3 := PR)
  (fun m => impureC ST D (inr OPrint) 0 (cstC U PR m))
  ofT
  (comp_is_continuous (P1 := PR) (P2 := CONT_DCPO U PR) (P3 := PR)
     (impureC ST D (inr OPrint) 0) (cstC U PR)
     (impureC_continuous_k ST D (inr OPrint) 0) (cstC_continuous U PR))
  (cont ofTC)).
Qed.

Definition ploop_body : CONT TT PR :=
@Build_CONT TT PR (fun p : TT => printK D 0 (ofT p))
  ploop_body_cont.

Definition ploop : TT := toT (getK D ploop_body).
Definition pknot : PR := putK D ploop (getK D ploop_body).

(* the knot starts the loop from the store ploop *)
Lemma wp_pknot_start (Q : CONT (DS D) V) (s : TT) :
wpS pknot Q s = wpS (getK D ploop_body) Q ploop.
Proof.
unfold pknot. apply wpS_put.
Qed.

(* one round of the loop applies the effect of a print *)
Lemma wp_ploop_round (Q : CONT (DS D) V) :
wpS (getK D ploop_body) Q ploop = printV (wpS (getK D ploop_body) Q ploop).
Proof.
etransitivity; [apply wpS_get | ]. cbn [ploop_body fonc].
etransitivity; [apply wpS_print | ]. f_equal.
unfold ploop. rewrite gas_of_tree. reflexivity.
Qed.

End StoreWp.

(* costs: a print costs one unit *)
Section StoreCost.

Variable D : DCPO.

Local Abbreviation TT :=
  (@dcpo_cpo (T12 sname oop (stGL par_adm) (stGB par_adm) ouGL ouGB D)).
Local Abbreviation wpC := (wpS KV (er_plus er_one)
  (er_plus_cont_right er_one) D).

Lemma er_plus_one_fix (x : ENNReal) : x = er_plus er_one x -> x = er_inf.
Proof.
destruct x as [[a Ha] | ]; intro H; [ | reflexivity].
exfalso. unfold er_one, er_of_R, er_plus in H. cbn in H.
injection H as H. lra.
Qed.

(* the printing knot never stops and pays at each round: infinite cost *)
Theorem cost_pknot (Q : CONT (DSt TT D) KV) (s : TT) :
wpC (pknot D) Q s
= er_inf.
Proof.
rewrite (wp_pknot_start KV (er_plus er_one)
  (er_plus_cont_right er_one) D Q s).
apply er_plus_one_fix.
exact (wp_ploop_round KV (er_plus er_one)
  (er_plus_cont_right er_one) D Q).
Qed.

End StoreCost.
