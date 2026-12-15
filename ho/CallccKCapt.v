(* Without (B), or (Nat), the congruence with the body rule is not complete. *)
From Stdlib Require Import FunctionalExtensionality.
From HO Require Import CallccKGen CallccKComplete.
From HO Require CallccK.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

Section Model.

Variable D : DCPO.
Variable ansA : PADM.
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL D ansA) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB D) GB2).
Local Abbreviation TP := (T12 ccop A2 (ccGL D ansA) (ccGB D) GL2 GB2 D).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB D).
Local Abbreviation PR := (Compat.itree ST D).
Local Abbreviation LT := (GSL SA GL TP).
Local Abbreviation BT := (GSB SA GB TP).
Local Abbreviation LabS := (Lab SA LT D).
Local Abbreviation PosS := (Pos SA BT).
Local Abbreviation RTS := (Root SA LT BT D).
Local Abbreviation toT := (gof_tree SA GL GB D).
Local Abbreviation ofT := (gas_tree SA GL GB D).
Local Abbreviation toTC := (gfoldTC SA GL GB D).
Local Abbreviation ofTC := (gunfoldTC SA GL GB D).
Local Abbreviation R := (pob ansA TP).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation HD := (CONT_DCPO KD TT).
Local Abbreviation Y := (CONT_DCPO KD R).
Local Abbreviation EV := (CONT_DCPO TT Y).
Local Abbreviation RV := (CallccKGen.RV D ansA A2 GL2 GB2).
Local Abbreviation NR := (CallccKGen.NR D ansA A2 GL2 GB2).
Local Abbreviation CM := (cont_functor RV D).
Local Abbreviation SG := (LIFT_CPO U).

Local Abbreviation kont := (CallccKGen.kont D ansA A2 GL2 GB2).
Local Abbreviation core := (CallccKGen.core D ansA A2 GL2 GB2).
Local Abbreviation kd := (CallccKGen.kd D ansA A2 GL2 GB2).
Local Abbreviation kidK := (CallccKGen.kidK D ansA A2 GL2 GB2).
Local Abbreviation subk := (CallccKGen.subk D ansA A2 GL2 GB2).
Local Abbreviation kont_cont_kappa := (CallccKGen.kont_cont_kappa D ansA A2 GL2 GB2).
Local Abbreviation kont_cont_k := (CallccKGen.kont_cont_k D ansA A2 GL2 GB2).
Local Abbreviation kont_cont_r := (CallccKGen.kont_cont_r D ansA A2 GL2 GB2).
Local Abbreviation kd_continuous := (CallccKGen.kd_continuous D ansA A2 GL2 GB2).
Local Abbreviation kidK_continuous := (CallccKGen.kidK_continuous D ansA A2 GL2 GB2).
Local Abbreviation subk_cont_kappa := (CallccKGen.subk_cont_kappa D ansA A2 GL2 GB2).
Local Abbreviation subk_cont_K := (CallccKGen.subk_cont_K D ansA A2 GL2 GB2).
Local Abbreviation subk_cont_r := (CallccKGen.subk_cont_r D ansA A2 GL2 GB2).
Local Abbreviation EVC := (CallccKGen.EVC D ansA A2 GL2 GB2).
Local Abbreviation ccT := (CallccKGen.ccT D ansA A2 GL2 GB2).
Local Abbreviation thrk := (CallccKGen.thrk D ansA A2 GL2 GB2).
Local Abbreviation callccK := (CallccKGen.callccK D ansA A2 GL2 GB2).
Local Abbreviation abortK := (CallccKGen.abortK D ansA A2 GL2 GB2).
Local Abbreviation emptyK := (CallccKGen.emptyK D ansA A2 GL2 GB2).
Local Abbreviation rootS := (CallccKGen.rootS D ansA A2 GL2 GB2).
Local Abbreviation rootP := (CallccKGen.rootP D ansA A2 GL2 GB2).
Local Abbreviation rootS_bot := (CallccKGen.rootS_bot D ansA A2 GL2 GB2).


(* the model: abort o results tauR o; call/cc gives its body sR after kappa *)
Variables tauR sR : CONT R R.
Hypothesis tau_s : forall r, fonc tauR (fonc sR r) = r.
Hypothesis tau_bot : fonc tauR (@bot R) = @bot R.

Definition core_T (r : CONT TT Y) (h : CONT KD TT) (c : CONT D R) : R :=
fonc (fonc r (fonc h (ccomp sR c))) c.

Lemma core_T_gen (P : DCPO) (h : CONT KD TT) (rr : P -> CONT TT Y)
(c : P -> CONT D R) :
is_continuous (P1 := P) (P2 := EV) rr ->
is_continuous (P1 := P) (P2 := KD) c ->
is_continuous (P1 := P) (P2 := R) (fun p => core_T (rr p) h (c p)).
Proof.
intros Hr Hc.
apply (comp_is_continuous (P1 := P) (P2 := PROD_DCPO Y KD) (P3 := R)
  eval (fun p => (fonc (rr p) (fonc h (ccomp sR (c p))), c p))
  (eval_is_continuous (A := KD) (B := R))).
apply (pairing_is_continuous P Y KD); [ | exact Hc].
apply (comp_is_continuous (P1 := P) (P2 := PROD_DCPO EV TT) (P3 := Y)
  eval (fun p => (rr p, fonc h (ccomp sR (c p))))
  (eval_is_continuous (A := TT) (B := Y))).
apply (pairing_is_continuous P EV TT); [exact Hr | ].
exact (comp_is_continuous (P1 := P) (P2 := KD) (P3 := TT)
  (fonc h) (fun p => ccomp sR (c p)) (cont h)
  (comp_is_continuous (P1 := P) (P2 := KD) (P3 := KD)
     (fun c0 => ccomp sR c0) c (ccomp_continuous_arg D R R sR) Hc)).
Qed.

Lemma core_T_cont_h (r : CONT TT Y) (c : CONT D R) :
is_continuous (P1 := HD) (P2 := R) (fun h => core_T r h c).
Proof.
exact (comp_is_continuous (P1 := HD) (P2 := Y) (P3 := R)
  (fun y : CONT KD R => fonc y c) (fun h : CONT KD TT => fonc r (fonc h (ccomp sR c)))
  (eval_at_continuous KD R c)
  (comp_is_continuous (P1 := HD) (P2 := TT) (P3 := Y)
     (fonc r) (fun h : CONT KD TT => fonc h (ccomp sR c)) (cont r)
     (eval_at_continuous KD TT (ccomp sR c)))).
Qed.

Lemma core_T_mono (r r' : CONT TT Y) (h : CONT KD TT) (c c' : CONT D R) :
ord (p := EV) r r' -> (forall d, ord (p := R) (fonc c d) (fonc c' d)) ->
ord (p := R) (core_T r h c) (core_T r' h c').
Proof.
intros Hr Hc. unfold core_T.
assert (Hs : ord (p := KD) (ccomp sR c) (ccomp sR c')).
{ intro d. apply (continuous_implies_monotonic _ (cont sR)). apply Hc. }
assert (Ht : fonc h (ccomp sR c) <= fonc h (ccomp sR c')).
{ apply (continuous_implies_monotonic _ (cont h)). exact Hs. }
apply (trans (p := R) _ (fonc (fonc r' (fonc h (ccomp sR c))) c));
  [exact (Hr _ c) | ].
apply (trans (p := R) _ (fonc (fonc r' (fonc h (ccomp sR c'))) c)).
- exact (continuous_implies_monotonic _ (cont r') _ _ Ht c).
- apply (continuous_implies_monotonic _ (cont (fonc r' (fonc h (ccomp sR c'))))).
  exact Hc.
Qed.

(* the other operations *)
Variable tauE : forall a : A2, CONT (LT (inr a)) (NR (BT (inr a))).

Local Abbreviation tauAp := (CallccKGen.tauAp D ansA A2 GL2 GB2 tauE).
Local Abbreviation tauAp_cont_c := (CallccKGen.tauAp_cont_c D ansA A2 GL2 GB2 tauE).
Local Abbreviation tauAp_cont_u := (CallccKGen.tauAp_cont_u D ansA A2 GL2 GB2 tauE).

(* one step of the model, given the label and the subtrees *)
Definition brv_T (r : CONT TT Y) (l : LabS) (K : CONT PosS PR)
(kappa : CONT D R) : R :=
match l with
| existT _ o v =>
    match o return LabF SA LT D o -> R with
    | None => fun x => fonc kappa x
    | Some x =>
        match x return LabF SA LT D (Some x) -> R with
        | inl c =>
            match c return LabF SA LT D (Some (inl c)) -> R with
            | Callcc => fun h => core_T r h (kont r (kd K) kappa)
            | Abort => fun o => fonc tauR o
            end
        | inr a => fun u => tauAp a u (subk r K kappa a)
        end
    end v
end.

Definition Gv_T (r : CONT TT Y) (lo : LIFT LabS) (K : CONT PosS PR)
(kappa : CONT D R) : R :=
match lo with
| lift l => brv_T r l K kappa
| lbot => @bot R
end.

Lemma Gv_T_cont_kappa (r : CONT TT Y) (lo : LIFT LabS) (K : CONT PosS PR) :
is_continuous (P1 := KD) (P2 := R) (Gv_T r lo K).
Proof.
destruct lo as [([[[ | ] | a] | ] & v) | ]; cbn [Gv_T brv_T].
- exact (core_T_gen KD v (fun _ => r) (kont r (kd K))
    (cst_is_continuous (P1 := KD) (P2 := EV) r)
    (kont_cont_kappa r (kd K))).
- apply (cst_is_continuous (P1 := KD) (P2 := R)).
- exact (comp_is_continuous (P1 := KD) (P2 := CONT_DCPO (BT (inr a)) R)
    (P3 := R) (tauAp a v) (fun kappa => subk r K kappa a)
    (tauAp_cont_c a v) (subk_cont_kappa r K a)).
- exact (eval_at_continuous D R v).
- apply (cst_is_continuous (P1 := KD) (P2 := R)).
Qed.

Lemma brv_T_cont_K (r : CONT TT Y) (l : LabS) (kappa : CONT D R) :
is_continuous (P1 := CONT_DCPO PosS PR) (P2 := R)
  (fun K => brv_T r l K kappa).
Proof.
destruct l as ([[[ | ] | a] | ] & v); cbn [brv_T].
- exact (core_T_gen (CONT_DCPO PosS PR) v (fun _ => r)
    (fun K => kont r (kd K) kappa)
    (cst_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := EV) r)
    (comp_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := CONT_DCPO D PR)
       (P3 := KD) (fun k => kont r k kappa) kd
       (kont_cont_k r kappa) kd_continuous)).
- apply (cst_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := R)).
- exact (comp_is_continuous (P1 := CONT_DCPO PosS PR)
    (P2 := CONT_DCPO (BT (inr a)) R) (P3 := R) (tauAp a v)
    (fun K => subk r K kappa a) (tauAp_cont_c a v) (subk_cont_K r kappa a)).
- apply (cst_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := R)).
Qed.

Lemma brv_T_cont_l (r : CONT TT Y) (K : CONT PosS PR) (kappa : CONT D R) :
is_continuous (P1 := LabS) (P2 := R) (fun l => brv_T r l K kappa).
Proof.
apply (sg_case_continuous (option SA) (LabF SA LT D) R).
intros [[[ | ] | a] | ]; unfold sg; cbn [brv_T].
- exact (core_T_cont_h r (kont r (kd K) kappa)).
- exact (cont tauR).
- exact (tauAp_cont_u a (subk r K kappa a)).
- exact (cont kappa).
Qed.

Local Abbreviation GD := (PROD_DCPO (LIFT_DCPO LabS) (CONT_DCPO PosS PR)).

Lemma Gv_T_cont_pair (r : CONT TT Y) (kappa : CONT D R) :
is_continuous (P1 := GD) (P2 := R)
  (fun c : LIFT LabS * CONT PosS PR => Gv_T r (fst c) (snd c) kappa).
Proof.
apply (argwise_continuous (A := LIFT_DCPO LabS) (B := CONT_DCPO PosS PR)
  (C := R) (fun c => Gv_T r (fst c) (snd c) kappa)).
- intros [l | ].
  + exact (brv_T_cont_K r l kappa).
  + exact (cst_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := R)
      (@bot R)).
- intro K.
  exact (sext_continuous LabS R (fun l => brv_T r l K kappa)
    (brv_T_cont_l r K kappa)).
Qed.

Lemma Gv_T_cont_t (r : CONT TT Y) (kappa : CONT D R) :
is_continuous (P1 := TT) (P2 := R)
  (fun t => Gv_T r (RTS (ofT t)) (kidK (ofT t)) kappa).
Proof.
apply (comp_is_continuous (P1 := TT) (P2 := GD) (P3 := R)
  (fun c : LIFT LabS * CONT PosS PR => Gv_T r (fst c) (snd c) kappa)
  (fun t : TT => (RTS (ofT t), kidK (ofT t))) (Gv_T_cont_pair r kappa)).
apply (pairing_is_continuous TT (LIFT_DCPO LabS) (CONT_DCPO PosS PR)).
- exact (comp_is_continuous (P1 := TT) (P2 := PR) (P3 := LIFT_DCPO LabS)
    RTS ofT (Root_continuous SA LT BT D) (cont ofTC)).
- exact (comp_is_continuous (P1 := TT) (P2 := PR)
    (P3 := CONT_DCPO PosS PR) kidK ofT kidK_continuous (cont ofTC)).
Qed.

Lemma Gv_T_cont_r (lo : LIFT LabS) (K : CONT PosS PR) (kappa : CONT D R) :
is_continuous (P1 := EV) (P2 := R) (fun r => Gv_T r lo K kappa).
Proof.
destruct lo as [([[[ | ] | a] | ] & v) | ]; cbn [Gv_T brv_T].
- exact (core_T_gen EV v (fun r => r) (fun r => kont r (kd K) kappa)
    (id_is_continuous (P := EV)) (kont_cont_r (kd K) kappa)).
- apply (cst_is_continuous (P1 := EV) (P2 := R)).
- exact (comp_is_continuous (P1 := EV) (P2 := CONT_DCPO (BT (inr a)) R)
    (P3 := R) (tauAp a v) (fun r => subk r K kappa a)
    (tauAp_cont_c a v) (subk_cont_r K kappa a)).
- apply (cst_is_continuous (P1 := EV) (P2 := R)).
- apply (cst_is_continuous (P1 := EV) (P2 := R)).
Qed.

Definition PhiY_T (r : CONT TT Y) (t : TT) : CONT KD R :=
@Build_CONT KD R (Gv_T r (RTS (ofT t)) (kidK (ofT t)))
  (Gv_T_cont_kappa r (RTS (ofT t)) (kidK (ofT t))).

Lemma PhiY_T_cont (r : CONT TT Y) :
is_continuous (P1 := TT) (P2 := Y) (PhiY_T r).
Proof.
apply (into_cont TT KD R). intro kappa. exact (Gv_T_cont_t r kappa).
Qed.

Definition PhiC_T (r : CONT TT Y) : CONT TT Y :=
@Build_CONT TT Y (PhiY_T r) (PhiY_T_cont r).

Lemma PhiC_T_continuous : is_continuous (P1 := EV) (P2 := EV) PhiC_T.
Proof.
apply (into_cont EV TT Y). intro t.
apply (into_cont EV KD R (fun r => PhiY_T r t)). intro kappa.
exact (Gv_T_cont_r (RTS (ofT t)) (kidK (ofT t)) kappa).
Qed.

(* the denotation in the model *)
Definition evC_T : CONT TT Y := ffix (X := EVC) PhiC_T.

Definition evT_T (t : TT) (kappa : CONT D R) : R := fonc (fonc evC_T t) kappa.

Definition ev_T (m : PR) (kappa : CONT D R) : R := evT_T (toT m) kappa.

Lemma evT_T_eq (t : TT) (kappa : CONT D R) :
evT_T t kappa = Gv_T evC_T (RTS (ofT t)) (kidK (ofT t)) kappa.
Proof.
exact (f_equal (fun c : CONT TT Y => fonc (fonc c t) kappa)
  (eq_sym (ffix_fixpoint_eq (X := EVC) PhiC_T PhiC_T_continuous))).
Qed.

Lemma ev_T_pure (x : D) (kappa : CONT D R) :
ev_T (pure ST D x) kappa = fonc kappa x.
Proof.
unfold ev_T. rewrite evT_T_eq, gas_of_tree, rootP. reflexivity.
Qed.

Lemma ev_T_fbot (kappa : CONT D R) : ev_T (fbot ST D) kappa = @bot R.
Proof.
unfold ev_T. rewrite evT_T_eq, gas_of_tree, rootS_bot. reflexivity.
Qed.

Lemma evT_T_bot (kappa : CONT D R) : evT_T (@bot TT) kappa = @bot R.
Proof.
apply (antisym (p := R)); [ | apply (@bot_least R)].
rewrite <- (ev_T_fbot kappa).
apply (continuous_implies_monotonic _ (cont evC_T) _ _ (@bot_least TT (toT (fbot ST D))) kappa).
Qed.

Lemma ev_T_abort_node (o : R) (k : CONT EmptyB PR) (kappa : CONT D R) :
ev_T (impureC ST D (inl Abort) o k) kappa = fonc tauR o.
Proof.
unfold ev_T. rewrite evT_T_eq, gas_of_tree, rootS. reflexivity.
Qed.

Lemma ev_T_abort (o : R) (kappa : CONT D R) : ev_T (abortK o) kappa = fonc tauR o.
Proof.
exact (ev_T_abort_node o emptyK kappa).
Qed.

Lemma ev_T_E_node (a : A2) (u : LT (inr a)) (k : CONT (BT (inr a)) PR)
(kappa : CONT D R) :
ev_T (impureC ST D (inr a) u k) kappa =
tauAp a u (CallccKGen.kontE D ansA A2 GL2 GB2 evC_T a k kappa).
Proof.
unfold ev_T at 1. rewrite evT_T_eq, gas_of_tree, rootS.
cbn [lop sg Gv_T brv_T]. rewrite (CallccKGen.subk_node D ansA A2 GL2 GB2).
reflexivity.
Qed.

Lemma ev_T_callcc (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
ev_T (callccK h k) kappa = core_T evC_T h (kont evC_T k kappa).
Proof.
unfold ev_T at 1. rewrite evT_T_eq, gas_of_tree.
unfold callccK, CallccKGen.callccK. rewrite rootS. cbn [lop sg Gv_T brv_T].
rewrite (CallccKGen.kd_node D ansA A2 GL2 GB2). reflexivity.
Qed.

Lemma ev_T_callcc_core (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
ev_T (impureC ST D (inl Callcc) h k) kappa = core_T evC_T h (kont evC_T k kappa).
Proof.
exact (ev_T_callcc h k kappa).
Qed.

Lemma kont_T_ret (kappa : CONT D R) : kont evC_T (fret ST D) kappa = kappa.
Proof.
apply CONT_equal. extensionality d. exact (ev_T_pure d kappa).
Qed.

Local Abbreviation tauAp_mono := (CallccKGen.tauAp_mono D ansA A2 GL2 GB2 tauE).
Local Abbreviation kontE := (CallccKGen.kontE D ansA A2 GL2 GB2).
Local Abbreviation at2_cont := (CallccKGen.at2_cont D ansA A2 GL2 GB2).

(* one step of the model, on each kind of program *)
Section Steps.

Variable phi : CONT TT Y.

Lemma stp_T (m : PR) (kappa : CONT D R) :
fonc (fonc (PhiC_T phi) (toT m)) kappa = Gv_T phi (RTS m) (kidK m) kappa.
Proof.
change (Gv_T phi (RTS (ofT (toT m))) (kidK (ofT (toT m))) kappa =
  Gv_T phi (RTS m) (kidK m) kappa).
now rewrite gas_of_tree.
Qed.

Lemma stp_T_bot (kappa : CONT D R) :
fonc (fonc (PhiC_T phi) (toT (fbot ST D))) kappa = @bot R.
Proof.
rewrite stp_T, rootS_bot. reflexivity.
Qed.

Lemma stp_T_pure (x : D) (kappa : CONT D R) :
fonc (fonc (PhiC_T phi) (toT (pure ST D x))) kappa = fonc kappa x.
Proof.
rewrite stp_T, rootP. reflexivity.
Qed.

Lemma stp_T_abort (o : R) (k : CONT EmptyB PR) (kappa : CONT D R) :
fonc (fonc (PhiC_T phi) (toT (impureC ST D (inl Abort) o k))) kappa = fonc tauR o.
Proof.
rewrite stp_T, rootS. reflexivity.
Qed.

Lemma stp_T_callcc (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
fonc (fonc (PhiC_T phi) (toT (impureC ST D (inl Callcc) h k))) kappa =
core_T phi h (kont phi k kappa).
Proof.
rewrite stp_T, rootS. cbn [lop sg Gv_T brv_T].
rewrite (CallccKGen.kd_node D ansA A2 GL2 GB2). reflexivity.
Qed.

Lemma stp_T_E (a : A2) (u : LT (inr a)) (k : CONT (BT (inr a)) PR)
(kappa : CONT D R) :
fonc (fonc (PhiC_T phi) (toT (impureC ST D (inr a) u k))) kappa =
tauAp a u (kontE phi a k kappa).
Proof.
rewrite stp_T, rootS. cbn [lop sg Gv_T brv_T].
rewrite (CallccKGen.subk_node D ansA A2 GL2 GB2). reflexivity.
Qed.

End Steps.

Lemma evC_T_fix : PhiC_T evC_T = evC_T.
Proof.
exact (ffix_fixpoint_eq (X := EVC) PhiC_T PhiC_T_continuous).
Qed.

Lemma PhiC_T_mono (phi psi : CONT TT Y) :
ord (p := EV) phi psi -> ord (p := EV) (PhiC_T phi) (PhiC_T psi).
Proof.
exact (continuous_implies_monotonic _ PhiC_T_continuous phi psi).
Qed.

Lemma below_adm_T : admissible (X := EV) (fun phi => ord (p := EV) phi evC_T).
Proof.
exact (admissible_le (X := EV) (Y := EV) (fun phi => phi) evC_T
  (id_is_continuous (P := EV))).
Qed.

(* the approximations of ev_T, on a bind *)
Definition P1_T (phi : CONT TT Y) : Prop :=
ord (p := EV) phi evC_T /\
forall (m : PR) (g : CONT D PR) (kappa : CONT D R),
  ord (p := R) (fonc (fonc phi (toT (fbind m g))) kappa)
    (ev_T m (kont evC_T g kappa)).

Definition P2_T (phi : CONT TT Y) : Prop :=
ord (p := EV) phi evC_T /\
forall (m : PR) (g : CONT D PR) (kappa : CONT D R),
  ord (p := R) (fonc (fonc phi (toT m)) (kont evC_T g kappa))
    (ev_T (fbind m g) kappa).

Lemma P1_T_adm : admissible (X := EV) P1_T.
Proof.
apply (admissible_and EV); [exact below_adm_T | ].
apply (admissible_forall (X := EV)). intro m.
apply (admissible_forall (X := EV)). intro g.
apply (admissible_forall (X := EV)). intro kappa.
exact (admissible_le (X := EV) (Y := R) _ _
  (at2_cont (toT (fbind m g)) kappa)).
Qed.

Lemma P2_T_adm : admissible (X := EV) P2_T.
Proof.
apply (admissible_and EV); [exact below_adm_T | ].
apply (admissible_forall (X := EV)). intro m.
apply (admissible_forall (X := EV)). intro g.
apply (admissible_forall (X := EV)). intro kappa.
exact (admissible_le (X := EV) (Y := R) _ _
  (at2_cont (toT m) (kont evC_T g kappa))).
Qed.

Lemma P1_T_step (phi : CONT TT Y) : P1_T phi -> P1_T (PhiC_T phi).
Proof.
intros (Hle & IH).
assert (Hle' : ord (p := EV) (PhiC_T phi) evC_T).
{ rewrite <- evC_T_fix. now apply PhiC_T_mono. }
split; [exact Hle' | ].
intros m g kappa.
destruct (itree_cases ST D m) as [E | [(x & E) | (a & u & k & E)]]; subst m.
- rewrite fbind_fbot, stp_T_bot. apply (@bot_least R).
- rewrite fbind_pure, ev_T_pure. exact (Hle' (toT (fonc g x)) kappa).
- rewrite fbind_impureC. destruct a as [[ | ] | a].
  + rewrite stp_T_callcc, ev_T_callcc_core.
    apply core_T_mono; [exact Hle | ].
    intro d. exact (IH (fonc k d) g kappa).
  + rewrite stp_T_abort, ev_T_abort_node. apply (refl (p := R)).
  + rewrite stp_T_E, ev_T_E_node. apply tauAp_mono.
    intro b. exact (IH (fonc k b) g kappa).
Qed.

Lemma P2_T_step (phi : CONT TT Y) : P2_T phi -> P2_T (PhiC_T phi).
Proof.
intros (Hle & IH).
assert (Hle' : ord (p := EV) (PhiC_T phi) evC_T).
{ rewrite <- evC_T_fix. now apply PhiC_T_mono. }
split; [exact Hle' | ].
intros m g kappa.
destruct (itree_cases ST D m) as [E | [(x & E) | (a & u & k & E)]]; subst m.
- rewrite stp_T_bot. apply (@bot_least R).
- rewrite stp_T_pure, fbind_pure. apply (refl (p := R)).
- rewrite fbind_impureC. destruct a as [[ | ] | a].
  + rewrite stp_T_callcc, ev_T_callcc_core.
    apply core_T_mono; [exact Hle | ].
    intro d. exact (IH (fonc k d) g kappa).
  + rewrite stp_T_abort, ev_T_abort_node. apply (refl (p := R)).
  + rewrite stp_T_E, ev_T_E_node. apply tauAp_mono.
    intro b. exact (IH (fonc k b) g kappa).
Qed.

(* ev_T maps the bind of programs to the bind of the continuation monad *)
Theorem ev_T_bind (m : PR) (g : CONT D PR) (kappa : CONT D R) :
ev_T (fbind m g) kappa = ev_T m (kont evC_T g kappa).
Proof.
apply (antisym (p := R)).
- assert (H : P1_T evC_T).
  { apply (ffix_ind (X := EVC) PhiC_T P1_T).
    - exact (continuous_implies_monotonic _ PhiC_T_continuous).
    - exact P1_T_adm.
    - split; [exact (CallccKGen.ev_bot_least D ansA A2 GL2 GB2 evC_T) | ].
      intros. apply (@bot_least R).
    - exact P1_T_step. }
  exact (proj2 H m g kappa).
- assert (H : P2_T evC_T).
  { apply (ffix_ind (X := EVC) PhiC_T P2_T).
    - exact (continuous_implies_monotonic _ PhiC_T_continuous).
    - exact P2_T_adm.
    - split; [exact (CallccKGen.ev_bot_least D ansA A2 GL2 GB2 evC_T) | ].
      intros. apply (@bot_least R).
    - exact P2_T_step. }
  exact (proj2 H m g kappa).
Qed.

(* the model as an interpretation of the two effects *)
Definition evK_T (k : CONT D PR) : CONT D CM := ccomp evC_T (ccomp toTC k).

Lemma inner_evK_T (k : CONT D PR) (kappa : CONT D R) :
@inner RV D D (evK_T k) kappa = kont evC_T k kappa.
Proof.
apply CONT_equal. reflexivity.
Qed.

Lemma core_T_cont_c (h : CONT KD TT) :
is_continuous (P1 := KD) (P2 := R) (core_T evC_T h).
Proof.
exact (core_T_gen KD h (fun _ => evC_T) (fun c => c)
  (cst_is_continuous (P1 := KD) (P2 := EV) evC_T) (id_is_continuous (P := KD))).
Qed.

Definition callccM1_T (h : CONT KD TT) : CM :=
@Build_CONT KD R (core_T evC_T h) (core_T_cont_c h).

Lemma callccM1_T_continuous : is_continuous (P1 := HD) (P2 := CM) callccM1_T.
Proof.
apply (into_cont HD KD R). intro c. exact (core_T_cont_h evC_T c).
Qed.

Theorem ev_T_callcc_bind (h : CONT KD TT) (k : CONT D PR) :
(fonc evC_T (toT (callccK h k)) : CONT KD R) =
@cont_bind RV D D (callccM1_T h) (evK_T k).
Proof.
apply CONT_equal. extensionality kappa.
change (ev_T (callccK h k) kappa =
  core_T evC_T h (@inner RV D D (evK_T k) kappa)).
rewrite inner_evK_T. apply ev_T_callcc.
Qed.

Definition cc_hd_T (a : ccop) : CONT (LT (inl a)) (NR (BT (inl a))) :=
match a as a' return CONT (LT (inl a')) (NR (BT (inl a'))) with
| Callcc => @Build_CONT HD CM callccM1_T callccM1_T_continuous
| Abort => @Build_CONT R (CONT_DCPO (CONT_DCPO EmptyB R) R)
    (fun o => cstC (CONT_DCPO EmptyB R) R (fonc tauR o))
    (comp_is_continuous (P1 := R) (P2 := R) (P3 := CONT_DCPO (CONT_DCPO EmptyB R) R)
       (cstC (CONT_DCPO EmptyB R) R) (fonc tauR)
       (cstC_continuous (CONT_DCPO EmptyB R) R) (cont tauR))
end.

Definition evM_T : MONAD_MORPHISM (G_monad SA GL GB D) NR :=
sum_interp ccop A2 (ccGL D ansA) (ccGB D) GL2 GB2 D NR cc_hd_T tauE.

Local Abbreviation hd_T := (sum_hd ccop A2 (ccGL D ansA) (ccGB D) GL2 GB2 D NR cc_hd_T tauE).

Lemma ev_T_node (a : SA) (u : LT a) (k : CONT (BT a) PR) :
(fonc evC_T (toT (impureC ST D a u k)) : CONT KD R) =
bind NR (BT a) D (fonc (hd_T a) u) (ccomp evC_T (ccomp toTC k)).
Proof.
destruct a as [[ | ] | a].
- exact (ev_T_callcc_bind u k).
- apply CONT_equal. extensionality kappa. exact (ev_T_abort_node u k kappa).
- apply CONT_equal. extensionality kappa.
  etransitivity; [exact (ev_T_E_node a u k kappa) | ].
  apply (f_equal (tauAp a u)). apply CONT_equal. reflexivity.
Qed.

Theorem evM_T_ev (m : PR) : (evM_T D m : CONT KD R) = fonc evC_T (toT m).
Proof.
symmetry.
apply (interp_unique_at SA LT BT NR hd_T D (ccomp evC_T toTC)).
- apply CONT_equal. extensionality kappa. exact (ev_T_fbot kappa).
- intro d. apply CONT_equal. extensionality kappa. exact (ev_T_pure d kappa).
- intros a u k. rewrite (CallccKGen.vis_impureC D ansA A2 GL2 GB2).
  etransitivity; [exact (ev_T_node a u (ccomp k (sgC SA BT a))) | ].
  f_equal. apply CONT_equal. reflexivity.
Qed.

Corollary evM_T_ev_at (m : PR) (kappa : CONT D R) :
fonc (evM_T D m : CONT KD R) kappa = ev_T m kappa.
Proof.
now rewrite evM_T_ev.
Qed.

Lemma evM_T_ext (m1 m2 : PR) :
(forall kappa, ev_T m1 kappa = ev_T m2 kappa) -> evM_T D m1 = evM_T D m2.
Proof.
intro H.
change (@eq (CONT KD R) (evM_T D m1) (evM_T D m2)).
rewrite !evM_T_ev. apply CONT_equal. extensionality kappa. exact (H kappa).
Qed.


(* a abort to c results tauR after c *)
Lemma kont_T_thrk (c kappa : CONT D R) : kont evC_T (thrk c) kappa = ccomp tauR c.
Proof.
apply CONT_equal. extensionality d. exact (ev_T_abort (fonc c d) kappa).
Qed.

Lemma ev_T_ccT (h : CONT KD TT) (kappa : CONT D R) :
ev_T (ccT h) kappa = evT_T (fonc h (ccomp sR kappa)) kappa.
Proof.
rewrite (CallccKGen.ccT_callccK D ansA A2 GL2 GB2), ev_T_callcc, kont_T_ret.
reflexivity.
Qed.

Lemma ev_T_ofT (t : TT) (kappa : CONT D R) : ev_T (ofT t) kappa = evT_T t kappa.
Proof.
unfold ev_T. now rewrite gof_as_tree.
Qed.

Local Abbreviation TM := (G_monad SA GL GB D).

(* the congruence without (B): equation 2, abort of bot, bodies, Definition 4.1 *)
Inductive ccbB : forall E : DCPO, TM E -> TM E -> Prop :=
| ccbB_eq1 : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT m) ->
    ccbB D (ccT h) m
| ccbB_eq2 : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT (fbind m (thrk k))) ->
    ccbB D (ccT h) m
| ccbB_abort_bot : ccbB D (abortK (@bot R)) (fbot ST D)
| ccbB_body : forall h h' : CONT KD TT,
    (forall k, ccbB D (ofT (fonc h k)) (ofT (fonc h' k))) ->
    ccbB D (ccT h) (ccT h')
| ccbB_refl : forall E m, ccbB E m m
| ccbB_sym : forall E m1 m2, ccbB E m1 m2 -> ccbB E m2 m1
| ccbB_trans : forall E m1 m2 m3, ccbB E m1 m2 -> ccbB E m2 m3 -> ccbB E m1 m3
| ccbB_bind : forall (E F : DCPO) (m1 m2 : TM E) (f1 f2 : CONT E (TM F)),
    ccbB E m1 m2 -> (forall x, ccbB F (fonc f1 x) (fonc f2 x)) ->
    ccbB F (bind TM E F m1 f1) (bind TM E F m2 f2)
| ccbB_lub : forall (E : DCPO) (S1 S2 : Setof (TM E))
    (Hd1 : is_directed (P := TM E) S1) (Hd2 : is_directed (P := TM E) S2)
    (Rel : TM E -> TM E -> Prop),
    (forall m m', Rel m m' -> ccbB E m m') ->
    (forall m1, member S1 m1 -> exists m2, member S2 m2 /\ Rel m1 m2) ->
    (forall m2, member S2 m2 -> exists m1, member S1 m1 /\ Rel m2 m1) ->
    ccbB E (lub (d := TM E) S1 Hd1) (lub (d := TM E) S2 Hd2).

Theorem ccbB_sound_T (E : DCPO) (m1 m2 : TM E) :
ccbB E m1 m2 -> evM_T E m1 = evM_T E m2.
Proof.
intro H.
induction H as [h m Hh | h m Hh | | h h' _ IH | E m | E m1 m2 _ IH |
  E m1 m2 m3 _ IH1 _ IH2 | E F m1 m2 f1 f2 _ IHm _ IHf |
  E S1 S2 Hd1 Hd2 Rel _ IH H1 H2].
- apply evM_T_ext. intro kappa. rewrite ev_T_ccT, Hh. reflexivity.
- apply evM_T_ext. intro kappa. rewrite ev_T_ccT, Hh.
  change (ev_T (fbind m (thrk (ccomp sR kappa))) kappa = ev_T m kappa).
  rewrite ev_T_bind, kont_T_thrk. f_equal.
  apply CONT_equal. extensionality d. apply tau_s.
- apply evM_T_ext. intro kappa. rewrite ev_T_abort, ev_T_fbot. exact tau_bot.
- apply evM_T_ext. intro kappa. rewrite !ev_T_ccT, <- !ev_T_ofT, <- !evM_T_ev_at.
  now rewrite IH.
- reflexivity.
- now symmetry.
- now transitivity (evM_T E m2).
- etransitivity; [apply (@mmor_bind _ _ evM_T E F m1 f1) | ].
  etransitivity; [ | symmetry; apply (@mmor_bind _ _ evM_T E F m2 f2)].
  rewrite IHm. f_equal. apply CONT_equal. cbn. extensionality x. apply IHf.
- destruct (@mmor_continuous _ _ evM_T E _ Hd1) as (Hd1' & Heq1).
  destruct (@mmor_continuous _ _ evM_T E _ Hd2) as (Hd2' & Heq2).
  etransitivity; [exact Heq1 | ].
  etransitivity; [ | symmetry; exact Heq2].
  apply lub_eq.
  apply set_equal; intro x; split; intro Hx.
  + destruct Hx as (y & Hy & Heq); subst.
    destruct (H1 _ Hy) as (m2 & Hm2 & Hr).
    exists m2. split; [exact Hm2 | ]. now rewrite (IH _ _ Hr).
  + destruct Hx as (y & Hy & Heq); subst.
    destruct (H2 _ Hy) as (m1 & Hm1 & Hr).
    exists m1. split; [exact Hm1 | ]. now rewrite (IH _ _ Hr).
Qed.

Corollary ccbB_ev_T (m1 m2 : PR) (kappa : CONT D R) :
ccbB D m1 m2 -> ev_T m1 kappa = ev_T m2 kappa.
Proof.
intro H. rewrite <- !evM_T_ev_at. now rewrite (ccbB_sound_T D m1 m2 H).
Qed.

End Model.

(* the counterexample: results are streams, tauR drops the head, sR adds bot *)
Section CounterB.

Local Abbreviation N := (discrete_DCPO nat).
Local Abbreviation V := (LIFT_CPO U).
Definition RS : CPO := CONT_CPO N V.

Definition tail_fun (r : RS) : RS :=
@Build_CONT N V (fun n => fonc r (S n)) (from_discrete_cont _).

Lemma tail_continuous : is_continuous (P1 := RS) (P2 := RS) tail_fun.
Proof.
apply (into_cont RS N V). intro n. exact (eval_at_continuous N V (S n)).
Qed.

Definition tailC : CONT RS RS := @Build_CONT RS RS tail_fun tail_continuous.

Definition cons_fun (r : RS) : RS :=
@Build_CONT N V (fun n => match n with 0 => @bot V | S m => fonc r m end)
  (from_discrete_cont _).

Lemma cons_continuous : is_continuous (P1 := RS) (P2 := RS) cons_fun.
Proof.
apply (into_cont RS N V). intros [ | m]; cbn.
- apply (cst_is_continuous (P1 := RS) (P2 := V)).
- exact (eval_at_continuous N V m).
Qed.

Definition consC : CONT RS RS := @Build_CONT RS RS cons_fun cons_continuous.

Lemma tail_cons (r : RS) : fonc tailC (fonc consC r) = r.
Proof.
apply CONT_equal. reflexivity.
Qed.

Lemma tail_bot : fonc tailC (@bot RS) = @bot RS.
Proof.
apply CONT_equal. reflexivity.
Qed.

Variable D : DCPO.
Variable d : D.
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation ansA := (const_padm RS).
Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL D ansA) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB D) GB2).
Local Abbreviation TP := (T12 ccop A2 (ccGL D ansA) (ccGB D) GL2 GB2 D).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB D).
Local Abbreviation PR := (Compat.itree ST D).
Local Abbreviation LT := (GSL SA GL TP).
Local Abbreviation BT := (GSB SA GB TP).
Local Abbreviation toT := (gof_tree SA GL GB D).
Local Abbreviation ofT := (gas_tree SA GL GB D).
Local Abbreviation R := (pob ansA TP).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation NR := (CallccKGen.NR D ansA A2 GL2 GB2).
Local Abbreviation ccT := (CallccKGen.ccT D ansA A2 GL2 GB2).
Local Abbreviation thrk := (CallccKGen.thrk D ansA A2 GL2 GB2).
Local Abbreviation abortK := (CallccKGen.abortK D ansA A2 GL2 GB2).
Local Abbreviation thr := (CallccKGen.thr D ansA A2 GL2 GB2).

Variable tauE : forall a : A2, CONT (LT (inr a)) (NR (BT (inr a))).

Local Abbreviation ev := (CallccKGen.ev D ansA A2 GL2 GB2 tauE).
Local Abbreviation evT_T := (evT_T D ansA A2 GL2 GB2 tailC consC tauE).
Local Abbreviation ev_T := (ev_T D ansA A2 GL2 GB2 tailC consC tauE).

(* the body: abort (cons (k d)) *)
Lemma hB_continuous :
is_continuous (P1 := KD) (P2 := TT) (fun k : CONT D R => thr (fonc consC (fonc k d))).
Proof.
exact (comp_is_continuous (P1 := KD) (P2 := R) (P3 := TT) thr
  (fun k : CONT D R => fonc consC (fonc k d))
  (CallccKGen.thr_continuous D ansA A2 GL2 GB2)
  (comp_is_continuous (P1 := KD) (P2 := R) (P3 := R) (fonc consC)
     (fun k : CONT D R => fonc k d) (cont consC) (eval_at_continuous D R d))).
Qed.

Definition hB : CONT KD TT := @Build_CONT KD TT _ hB_continuous.

(* the result that is lift tt everywhere *)
Definition ones : RS := @Build_CONT N V (fun _ => lift tt) (from_discrete_cont _).

Definition c1 : CONT D R := cstC D R ones.

Local Abbreviation lhsB := (fbind (ccT hB) (thrk c1)).
Local Abbreviation rhsB := (fbind (ofT (fonc hB c1)) (thrk c1)).

Lemma ev_T_lhsB (kappa : CONT D R) :
ev_T lhsB kappa = fonc consC (fonc tailC ones).
Proof.
rewrite (ev_T_bind D ansA A2 GL2 GB2 tailC consC tauE),
  (kont_T_thrk D ansA A2 GL2 GB2 tailC consC tauE),
  (ev_T_ccT D ansA A2 GL2 GB2 tailC consC tauE).
change (ev_T (abortK (fonc consC (fonc consC (fonc tailC ones))))
  (ccomp tailC c1) = fonc consC (fonc tailC ones)).
rewrite (ev_T_abort D ansA A2 GL2 GB2 tailC consC tauE).
apply tail_cons.
Qed.

Lemma ev_T_rhsB (kappa : CONT D R) : ev_T rhsB kappa = ones.
Proof.
change (ev_T (fbind (ofT (toT (abortK (fonc consC ones)))) (thrk c1)) kappa = ones).
rewrite gas_of_tree, (CallccKGen.fbind_abortK D ansA A2 GL2 GB2),
  (ev_T_abort D ansA A2 GL2 GB2 tailC consC tauE).
apply tail_cons.
Qed.

(* (B) holds for ev but cannot be derived without it *)
Theorem B_not_derivable :
(forall kappa, ev lhsB kappa = ev rhsB kappa) /\
~ ccbB D ansA A2 GL2 GB2 D lhsB rhsB.
Proof.
split.
- intro kappa. exact (ccb_ev D ansA A2 GL2 GB2 tauE lhsB rhsB kappa
    (ccb_capt D ansA A2 GL2 GB2 hB c1)).
- intro H.
  assert (E := ccbB_ev_T D ansA A2 GL2 GB2 tailC consC tail_cons tail_bot
    tauE lhsB rhsB c1 H).
  rewrite ev_T_lhsB, ev_T_rhsB in E.
  apply (f_equal (fun r : RS => fonc r 0)) in E. discriminate E.
Qed.

(* the right side of (Nat): the constant body k |-> h c >>= abort c *)
Local Abbreviation natN := (ccT (cstC KD TT (toT rhsB))).

(* hence (Nat) is not derivable either *)
Corollary Nat_not_derivable :
(forall kappa, ev lhsB kappa = ev natN kappa) /\
~ ccbB D ansA A2 GL2 GB2 D lhsB natN.
Proof.
split.
- intro kappa. rewrite (proj1 B_not_derivable kappa).
  rewrite (ev_ccT D ansA A2 GL2 GB2 tauE). reflexivity.
- intro H. apply (proj2 B_not_derivable).
  apply (ccbB_trans D ansA A2 GL2 GB2 D _ natN).
  + exact H.
  + apply ccbB_eq1. intro k. reflexivity.
Qed.

End CounterB.
