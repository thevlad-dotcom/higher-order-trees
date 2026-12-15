From Stdlib Require Import FunctionalExtensionality.
From HO Require Export CallccKGen.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* the output signature: print a number *)
Inductive pop : Type := CPrint.

Definition pGL (a : pop) : ADM := const_adm (discrete_DCPO nat).
Definition pGB (a : pop) : ADM := const_adm U.

(* call/cc and output: the sum of the two signatures *)
Section Callcc.

(* the values returned by programs, and the results *)
Variable D : DCPO.
Variable R : CPO.

(* the effect of printing on results *)
Variable pr : nat -> CONT R R.

Local Abbreviation ansR := (const_padm R).
Local Abbreviation SA := (ccop + pop)%type.
Local Abbreviation GL := (GL12 ccop pop (ccGL D ansR) pGL).
Local Abbreviation GB := (GB12 ccop pop (ccGB D) pGB).
Local Abbreviation TP := (T12 ccop pop (ccGL D ansR) (ccGB D) pGL pGB D).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB D).
Local Abbreviation PR := (Compat.itree ST D).
Local Abbreviation LT := (GSL SA GL TP).
Local Abbreviation BT := (GSB SA GB TP).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation CMP := (NR D ansR pop pGL pGB).

(* Print in the continuation monad: print, then continue *)
Definition prM (n : nat) : CONT (CONT_DCPO U R) R :=
@Build_CONT (CONT_DCPO U R) R (fun c : CONT U R => fonc (pr n) (fonc c tt))
  (comp_is_continuous (P1 := CONT_DCPO U R) (P2 := R) (P3 := R)
     (fonc (pr n)) (fun c : CONT U R => fonc c tt) (cont (pr n))
     (eval_at_continuous U R tt)).

Definition tauP (a : pop) : CONT (LT (inr a)) (CMP (BT (inr a))) :=
match a as a' return CONT (LT (inr a')) (CMP (BT (inr a'))) with
| CPrint => @Build_CONT (discrete_DCPO nat) (CONT_DCPO (CONT_DCPO U R) R) prM
    (@from_discrete_cont nat (CONT_DCPO (CONT_DCPO U R) R) prM)
end.

(* the generic development, at this signature *)
Definition evC : CONT TT (CONT_DCPO KD R) :=
CallccKGen.evC D ansR pop pGL pGB tauP.
Definition evT (t : TT) (kappa : CONT D R) : R :=
CallccKGen.evT D ansR pop pGL pGB tauP t kappa.
Definition ev (m : PR) (kappa : CONT D R) : R :=
CallccKGen.ev D ansR pop pGL pGB tauP m kappa.
Definition evk (k : CONT D PR) (kappa : CONT D R) : CONT D R :=
CallccKGen.evk D ansR pop pGL pGB tauP k kappa.
Definition thrC : CONT R TT := CallccKGen.thrC D ansR pop pGL pGB.
Definition callccK (h : CONT KD TT) (k : CONT D PR) : PR :=
CallccKGen.callccK D ansR pop pGL pGB h k.
Definition abortK (o : R) : PR := CallccKGen.abortK D ansR pop pGL pGB o.

Definition printK (n : nat) (m : PR) : PR :=
impureC ST D (inr CPrint) n (cstC U PR m).


(* bodies that abort to k x, then continue with g, all under w *)
Lemma ek_continuous (x : D) (g : CONT D PR) (w : CONT PR PR) :
is_continuous (P1 := KD) (P2 := TT)
  (fun k : CONT D R => gof_tree SA GL GB D (fonc w (fbind (abortK (fonc k x)) g))).
Proof.
exact (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := TT) (gof_tree SA GL GB D)
  (fun k : CONT D R => fonc w (fbind (abortK (fonc k x)) g)) (cont (gfoldTC SA GL GB D))
  (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := PR) (fonc w)
     (fun k : CONT D R => fbind (abortK (fonc k x)) g) (cont w)
     (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := PR)
        (fun m => fbind m g) (fun k : CONT D R => abortK (fonc k x))
        (@fbind_is_continuous_fst ST D D g)
        (comp_is_continuous (P1 := KD) (P2 := R) (P3 := PR) abortK
           (fun k : CONT D R => fonc k x)
           (cont (CallccKGen.abortKC D ansR pop pGL pGB))
           (eval_at_continuous D R x))))).
Qed.

Definition ekC (x : D) (g : CONT D PR) (w : CONT PR PR) : CONT KD TT :=
@Build_CONT KD TT
  (fun k : CONT D R => gof_tree SA GL GB D (fonc w (fbind (abortK (fonc k x)) g)))
  (ek_continuous x g w).

(* the equations of ev *)
Lemma ev_fbot (kappa : CONT D R) : ev (fbot ST D) kappa = @bot R.
Proof.
exact (CallccKGen.ev_fbot D ansR pop pGL pGB tauP kappa).
Qed.

Lemma ev_pure (x : D) (kappa : CONT D R) :
ev (pure ST D x) kappa = fonc kappa x.
Proof.
exact (CallccKGen.ev_pure D ansR pop pGL pGB tauP x kappa).
Qed.

Lemma ev_abort (o : R) (kappa : CONT D R) : ev (abortK o) kappa = o.
Proof.
exact (CallccKGen.ev_abort_node D ansR pop pGL pGB tauP o _ kappa).
Qed.

Lemma ev_print (n : nat) (m : PR) (kappa : CONT D R) :
ev (printK n m) kappa = fonc (pr n) (ev m kappa).
Proof.
exact (CallccKGen.ev_E_node D ansR pop pGL pGB tauP CPrint n (cstC U PR m)
  kappa).
Qed.

Lemma ev_callcc (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
ev (callccK h k) kappa = evT (fonc h (evk k kappa)) (evk k kappa).
Proof.
exact (CallccKGen.ev_callcc D ansR pop pGL pGB tauP h k kappa).
Qed.

(* ev maps the bind of programs to the bind of the continuation monad *)
Theorem ev_bind (m : PR) (g : CONT D PR) (kappa : CONT D R) :
ev (fbind m g) kappa = ev m (evk g kappa).
Proof.
exact (CallccKGen.ev_bind D ansR pop pGL pGB tauP m g kappa).
Qed.

(* nothing follows a abort *)
Lemma fbind_abortK (o : R) (g : CONT D PR) : fbind (abortK o) g = abortK o.
Proof.
exact (CallccKGen.fbind_abortK D ansR pop pGL pGB o g).
Qed.

Lemma ev_callcc_ek (x : D) (g : CONT D PR) (w : CONT PR PR)
(k : CONT D PR) (kappa : CONT D R) :
ev (callccK (ekC x g w) k) kappa =
ev (fonc w (fbind (abortK (ev (fonc k x) kappa)) g)) (evk k kappa).
Proof.
rewrite ev_callcc. unfold ev, CallccKGen.ev. reflexivity.
Qed.

(* a body that aborts to k x at the start abandons the rest of the body *)
Theorem callcc_abort (x : D) (g k : CONT D PR) (kappa : CONT D R) :
ev (callccK (ekC x g (idC PR)) k) kappa = ev (fonc k x) kappa.
Proof.
rewrite ev_callcc_ek. cbn [idC fonc]. rewrite fbind_abortK. apply ev_abort.
Qed.

(* ev is the pair of the interpretations of call/cc and of the output *)
Definition evM : MONAD_MORPHISM (G_monad SA GL GB D) CMP :=
CallccKGen.evM D ansR pop pGL pGB tauP.

Theorem evM_ev (m : PR) (kappa : CONT D R) :
fonc (evM D m : CONT KD R) kappa = ev m kappa.
Proof.
exact (CallccKGen.evM_ev_at D ansR pop pGL pGB tauP m kappa).
Qed.

Theorem evM_print (n : nat) :
evM U (trigger SA LT BT (inr CPrint) n) = prM n.
Proof.
exact (CallccKGen.evM_E D ansR pop pGL pGB tauP CPrint n).
Qed.

(* the congruence generated by the equations of call/cc *)
Definition cc_cong := CallccKGen.cc_cong D ansR pop pGL pGB.

Theorem cc_cong_ev (m1 m2 : PR) (kappa : CONT D R) :
cc_cong D m1 m2 -> ev m1 kappa = ev m2 kappa.
Proof.
exact (CallccKGen.cc_cong_ev D ansR pop pGL pGB tauP m1 m2 kappa).
Qed.

Lemma printK_trig (n : nat) (m : PR) :
printK n m = fbind (trig ST (inr CPrint) n) (cstC U PR m).
Proof.
exact (CallccKGen.impureC_trig D ansR pop pGL pGB D (inr CPrint) n
  (cstC U PR m)).
Qed.

Lemma fbind_printK (n : nat) (m : PR) (k : CONT D PR) :
fbind (printK n m) k = printK n (fbind m k).
Proof.
unfold printK. rewrite fbind_impureC. f_equal.
apply CONT_equal. extensionality u. destruct u. reflexivity.
Qed.

(* an example: print 1; y <- callcc (print 2; abort (k d1); print 3); print 4 *)
Section Example.

Variables d0 d1 : D.

Definition prK (n : nat) : CONT PR PR :=
@Build_CONT PR PR (printK n)
  (comp_is_continuous (P1 := PR) (P2 := CONT_DCPO U PR) (P3 := PR)
     (impureC ST D (inr CPrint) n) (cstC U PR)
     (impureC_continuous_k ST D (inr CPrint) n) (cstC_continuous U PR)).

Definition after : CONT D PR := cstC D PR (printK 3 (pure ST D d0)).

Definition last : CONT D PR := ccomp (prK 4) (fret ST D).

Definition example : PR := printK 1 (callccK (ekC d1 after (prK 2)) last).

(* 3 is not printed; the value passed to k is returned *)
Theorem ev_example (kappa : CONT D R) :
ev example kappa =
fonc (pr 1) (fonc (pr 2) (fonc (pr 4) (fonc kappa d1))).
Proof.
unfold example. rewrite ev_print, ev_callcc_ek.
change (fonc (pr 1) (ev (printK 2
    (fbind (abortK (ev (printK 4 (pure ST D d1)) kappa)) after))
    (evk last kappa)) =
  fonc (pr 1) (fonc (pr 2) (fonc (pr 4) (fonc kappa d1)))).
rewrite ev_print, fbind_abortK, ev_abort, ev_print, ev_pure. reflexivity.
Qed.

(* the program without call/cc: print 1, 2 and 4, then return d1 *)
Definition straight : PR := printK 1 (printK 2 (printK 4 (pure ST D d1))).

(* the early exit is congruent to it, by equation 2 alone *)
Theorem example_cong : cc_cong D example straight.
Proof.
unfold example, straight, cc_cong, CallccKGen.cc_cong.
rewrite (printK_trig 1 (callccK _ _)), (printK_trig 1 (printK 2 _)).
apply (CallccKGen.cc_cong_bind D ansR pop pGL pGB); [apply cong_refl | ].
intro t0. cbn [cstC fonc].
unfold callccK. rewrite CallccKGen.callccK_ccT.
apply cong_trans with (m2 := fbind (printK 2 (pure ST D d1)) last).
- apply (CallccKGen.cc_cong_bind D ansR pop pGL pGB);
    [ | intros; apply cong_refl].
  (* equation 2: the body is print 2; return d1, then abort to k *)
  apply cong_eqn. apply CallccKGen.cc_bind_esc. intro k.
  change (gof_tree SA GL GB D (printK 2 (fbind (abortK (fonc k d1)) after)) =
    gof_tree SA GL GB D (fbind (printK 2 (pure ST D d1))
      (CallccKGen.thrk D ansR pop pGL pGB k))).
  f_equal. rewrite fbind_abortK, fbind_printK, fbind_pure. reflexivity.
- rewrite fbind_printK, fbind_pure. apply cong_refl.
Qed.

(* hence the output of the early exit, from the congruence *)
Theorem ev_example_cong (kappa : CONT D R) :
ev example kappa =
fonc (pr 1) (fonc (pr 2) (fonc (pr 4) (fonc kappa d1))).
Proof.
rewrite (cc_cong_ev example straight kappa example_cong).
unfold straight. rewrite !ev_print, ev_pure. reflexivity.
Qed.

End Example.

End Callcc.

(* results are output trees: running a program *)
Section Out.

Variable D : DCPO.

Local Abbreviation OUT := (Compat.itree OutSig D).

Definition OUTP : CPO := Compat.itree OutSig D.

Definition printO (n : nat) : CONT OUTP OUTP :=
@Build_CONT OUT OUT (print D n) (print_continuous D n).

Local Abbreviation ansO := (const_padm OUTP).

Definition run (m : Compat.itree (GSigT (ccop + pop)
  (GL12 ccop pop (ccGL D ansO) pGL) (GB12 ccop pop (ccGB D) pGB) D) D) :
OUT :=
ev D OUTP printO m (fret OutSig D).

Theorem run_example (d0 d1 : D) :
run (example D OUTP d0 d1) =
print D 1 (print D 2 (print D 4 (pure OutSig D d1))).
Proof.
exact (ev_example D OUTP printO d0 d1 (fret OutSig D)).
Qed.

(* the same, from the congruence *)
Theorem run_example_cong (d0 d1 : D) :
run (example D OUTP d0 d1) =
print D 1 (print D 2 (print D 4 (pure OutSig D d1))).
Proof.
exact (ev_example_cong D OUTP printO d0 d1 (fret OutSig D)).
Qed.

End Out.

(* results in any domain, printing ignored: weakest preconditions *)
Section Wp.

Variable D : DCPO.
Variable V : CPO.

Local Abbreviation skip := (fun _ : nat => idC V).
Local Abbreviation PR := (Compat.itree (GSigT (ccop + pop)
  (GL12 ccop pop (ccGL D (const_padm V)) pGL)
  (GB12 ccop pop (ccGB D) pGB) D) D).

Definition cwp (m : PR) (Q : CONT D V) : V := ev D V skip m Q.

Definition cwpk (k : CONT D PR) (Q : CONT D V) : CONT D V :=
evk D V skip k Q.

Theorem cwp_ret (x : D) (Q : CONT D V) :
cwp (pure _ D x) Q = fonc Q x.
Proof.
exact (ev_pure D V skip x Q).
Qed.

Theorem cwp_bind (m : PR) (g : CONT D PR) (Q : CONT D V) :
cwp (fbind m g) Q = cwp m (cwpk g Q).
Proof.
exact (ev_bind D V skip m g Q).
Qed.

Theorem cwp_print (n : nat) (m : PR) (Q : CONT D V) :
cwp (printK D V n m) Q = cwp m Q.
Proof.
exact (ev_print D V skip n m Q).
Qed.

(* the body is verified with the postcondition of the continuation *)
Theorem cwp_callcc (h : CONT (CONT_DCPO D _) _) (k : CONT D PR)
(Q : CONT D V) :
cwp (callccK D V h k) Q =
evT D V skip (fonc h (cwpk k Q)) (cwpk k Q).
Proof.
exact (ev_callcc D V skip h k Q).
Qed.

(* aborting to k x gives the precondition of k x *)
Theorem cwp_abort (x : D) (g k : CONT D PR) (Q : CONT D V) :
cwp (callccK D V (ekC D V x g (idC PR)) k) Q = cwp (fonc k x) Q.
Proof.
exact (callcc_abort D V skip x g k Q).
Qed.

(* the weakest precondition of the early exit, from the congruence *)
Theorem cwp_example (d0 d1 : D) (Q : CONT D V) :
cwp (example D V d0 d1) Q = fonc Q d1.
Proof.
exact (ev_example_cong D V skip d0 d1 Q).
Qed.

(* the same weakest precondition with one state *)
Local Abbreviation SA := (ccop + pop)%type.
Local Abbreviation TP :=
  (T12 ccop pop (ccGL D (const_padm V)) (ccGB D) pGL pGB D).
Local Abbreviation LT :=
  (GSL SA (GL12 ccop pop (ccGL D (const_padm V)) pGL) TP).
Local Abbreviation BT := (GSB SA (GB12 ccop pop (ccGB D) pGB) TP).
Local Abbreviation RV := (CallccKGen.RV D (const_padm V) pop pGL pGB).
Local Abbreviation CM := (N RV).
Local Abbreviation unitSt := Monad.Iter.U.
Local Abbreviation SM1 := (DSN RV unitSt).
Local Abbreviation DS1 := (DSt unitSt).

(* a postcondition at the state s, as a function of the value *)
Definition atS (X : DCPO) (s : unitSt) (q : CONT (DS1 X) RV) : CONT X RV :=
ccomp q (@Build_CONT X (DS1 X) (fun d => (d, s)) (is_continuous_pair_fst s)).

Lemma atS_continuous (X : DCPO) (s : unitSt) :
is_continuous (P1 := QD RV (DS1 X)) (P2 := QD RV X) (atS X s).
Proof.
apply (into_cont (QD RV (DS1 X)) X RV). intro d.
exact (eval_at_continuous (DS1 X) RV (d, s)).
Qed.

(* the continuation monad into the state transformer over it *)
Definition to1 (X : DCPO) (x : CM X) : SM1 X :=
@Build_CONT unitSt (CM (DS1 X))
  (fun s => @Build_CONT (QD RV (DS1 X)) RV
     (fun q => fonc (x : CONT (QD RV X) RV) (atS X s q))
     (comp_is_continuous (P1 := QD RV (DS1 X)) (P2 := QD RV X) (P3 := RV)
        (fonc (x : CONT (QD RV X) RV)) (atS X s) (cont x)
        (atS_continuous X s)))
  (from_discrete_cont _).

(* the value, first component *)
Definition fstC (X : DCPO) : CONT (DS1 X) X :=
@Build_CONT (DS1 X) X fst (fst_is_continuous X unitSt).

Lemma onfst_continuous (X : DCPO) :
is_continuous (P1 := QD RV X) (P2 := QD RV (DS1 X))
  (fun q : CONT X RV => ccomp q (fstC X)).
Proof.
apply (into_cont (QD RV X) (DS1 X) RV). intro p.
exact (eval_at_continuous X RV (fst p)).
Qed.

(* back *)
Definition of1 (X : DCPO) (y : SM1 X) : CM X :=
@Build_CONT (QD RV X) RV
  (fun q => fonc (fonc (y : CONT unitSt (CM (DS1 X))) tt
     : CONT (QD RV (DS1 X)) RV) (ccomp q (fstC X)))
  (comp_is_continuous (P1 := QD RV X) (P2 := QD RV (DS1 X)) (P3 := RV)
     _ (fun q : CONT X RV => ccomp q (fstC X)) (cont _)
     (onfst_continuous X)).

Lemma of1_to1 (X : DCPO) (x : CM X) : of1 X (to1 X x) = x.
Proof.
apply CONT_equal. extensionality q.
change (fonc (x : CONT (QD RV X) RV) (atS X tt (ccomp q (fstC X))) =
  fonc (x : CONT (QD RV X) RV) q).
f_equal. now apply CONT_equal.
Qed.

Lemma to1_of1 (X : DCPO) (y : SM1 X) : to1 X (of1 X y) = y.
Proof.
apply CONT_equal. extensionality s. destruct s.
apply CONT_equal. extensionality q.
change (fonc (fonc (y : CONT unitSt (CM (DS1 X))) tt
     : CONT (QD RV (DS1 X)) RV) (ccomp (atS X tt q) (fstC X)) =
  fonc (fonc (y : CONT unitSt (CM (DS1 X))) tt
     : CONT (QD RV (DS1 X)) RV) q).
f_equal. apply CONT_equal. extensionality p. now destruct p as [d []].
Qed.

Lemma to1_continuous (X : DCPO) :
is_continuous (P1 := CM X) (P2 := SM1 X) (to1 X).
Proof.
apply (fonc_enough_for_cont (A := CM X) (B := unitSt) (C := CM (DS1 X))).
apply (exp_is_continuous (P := CM X) (A := unitSt) (B := CM (DS1 X))).
intro s.
apply (into_cont (CM X) (QD RV (DS1 X)) RV). intro q.
exact (eval_at_continuous (QD RV X) RV (atS X s q)).
Qed.

Lemma to1_strict (X : DCPO) : to1 X (bot (c := CM X)) = bot.
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
reflexivity.
Qed.

Lemma to1_ret (X : DCPO) (x : X) : to1 X (ret CM X x) = ret SM1 X x.
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
reflexivity.
Qed.

Lemma to1_bind (X E : DCPO) (m : CM X) (k : CONT X (CM E)) :
to1 E (bind CM X E m k) =
bind SM1 X E (to1 X m)
  (@Build_CONT X (SM1 E) (fun x => to1 E (fonc k x))
    (comp_is_continuous (to1 E) (fonc k) (to1_continuous E) (cont k))).
Proof.
apply CONT_equal. extensionality s.
apply CONT_equal. extensionality q.
cbn. f_equal. now apply CONT_equal.
Qed.

(* a strict continuous monad morphism *)
Definition to1m :
MONAD_MORPHISM (NR D (const_padm V) pop pGL pGB) (DSN RV unitSt) :=
@Build_MONAD_MORPHISM (NR D (const_padm V) pop pGL pGB) (DSN RV unitSt)
  (fun X x => to1 X x) (fun X => to1_continuous X)
  (fun X => to1_strict X) (fun X x => to1_ret X x)
  (fun X E m k => to1_bind X E m k).

Definition to1C (X : DCPO) : CONT (CM X) (SM1 X) :=
@Build_CONT (CM X) (SM1 X) (to1 X) (to1_continuous X).

(* the effects of evM, with one state *)
Definition op1 (a : SA) : CONT (LT a) (SM1 (BT a)) :=
ccomp (to1C (BT a))
  (sum_hd ccop pop (ccGL D (const_padm V)) (ccGB D) pGL pGB D
     (NR D (const_padm V) pop pGL pGB)
     (CallccKGen.cc_hd D (const_padm V) pop pGL pGB (tauP D V skip))
     (tauP D V skip) a).

(* the postcondition Q on the value, whatever the state *)
Definition post1 (Q : CONT D V) : CONT (DS1 D) RV := ccomp Q (fstC D).

Lemma post1_at (Q : CONT D V) (d : D) : fonc (post1 Q) (d, tt) = fonc Q d.
Proof.
reflexivity.
Qed.

(* the interpretation with one state is evM followed by to1 *)
Theorem dobs_evM (m : PR) :
dobs RV unitSt SA LT BT op1 D m = to1 D (evM D V skip D m).
Proof.
symmetry.
apply (ITM_free SA LT BT (DSN RV unitSt) op1
  (mmor_comp to1m (evM D V skip))).
intros a u.
change (to1 (BT a) (evM D V skip (BT a) (trigger SA LT BT a u)) =
  fonc (op1 a) u).
unfold evM, CallccKGen.evM, sum_interp.
rewrite interp_mor_trigger. reflexivity.
Qed.

(* cwp is the weakest precondition with one state *)
Theorem cwp_dowp (m : PR) (Q : CONT D V) :
dowp RV unitSt SA LT BT op1 D m (post1 Q) tt = cwp m Q.
Proof.
unfold dowp, dstate_wp, wp. rewrite dobs_evM.
change (fonc (evM D V skip D m : CONT (QD RV D) RV)
  (atS D tt (post1 Q)) = cwp m Q).
replace (atS D tt (post1 Q)) with Q by (now apply CONT_equal).
exact (evM_ev D V skip m Q).
Qed.

(* the early exit, with one state *)
Theorem dowp_example (d0 d1 : D) (Q : CONT D V) :
dowp RV unitSt SA LT BT op1 D (example D V d0 d1) (post1 Q) tt =
fonc Q d1.
Proof.
rewrite cwp_dowp. exact (cwp_example d0 d1 Q).
Qed.

End Wp.
