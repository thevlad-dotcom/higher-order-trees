(* ev with Callcc interpreted by any continuous S in the continuation monad. *)
From Stdlib Require Import List FunctionalExtensionality.
From HO Require Import CallccKGen.
From HO Require CallccK.
Import ListNotations.

Unset Implicit Arguments.

(* the denotation ev_S: ev, with SC for the call/cc of the continuation monad *)
Section Sem.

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
Local Abbreviation ofTC := (gunfoldTC SA GL GB D).
Local Abbreviation R := (pob ansA TP).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation HD := (CONT_DCPO KD TT).
Local Abbreviation Y := (CONT_DCPO KD R).
Local Abbreviation EV := (CONT_DCPO TT Y).
Local Abbreviation RV := (CallccKGen.RV D ansA A2 GL2 GB2).
Local Abbreviation NR := (CallccKGen.NR D ansA A2 GL2 GB2).
Local Abbreviation CM := (cont_functor RV D).

Local Abbreviation kont := (CallccKGen.kont D ansA A2 GL2 GB2).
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

(* the interpretations of the other operations *)
Definition tauTS : Type := forall a : A2, CONT (LT (inr a)) (NR (BT (inr a))).

Variable tauE : tauTS.

Local Abbreviation tauAp := (CallccKGen.tauAp D ansA A2 GL2 GB2 tauE).
Local Abbreviation tauAp_cont_c := (CallccKGen.tauAp_cont_c D ansA A2 GL2 GB2 tauE).
Local Abbreviation tauAp_cont_u := (CallccKGen.tauAp_cont_u D ansA A2 GL2 GB2 tauE).

(* an interpretation of call/cc in the continuation monad *)
Variable SC : CONT (CONT_DCPO KD CM) CM.

(* the body h on the continuation c, with Callcc given by SC *)
Definition core_S (r : CONT TT Y) (h : CONT KD TT) (c : CONT D R) : R :=
fonc (fonc SC (ccomp r h) : CONT KD R) c.

Lemma ccomp_cont_r (h : CONT KD TT) :
is_continuous (P1 := EV) (P2 := CONT_DCPO KD Y) (fun r => ccomp r h).
Proof.
apply (into_cont EV KD Y). intro c.
exact (eval_at_continuous TT Y (fonc h c)).
Qed.

Lemma core_S_gen (P : DCPO) (h : CONT KD TT) (rr : P -> CONT TT Y)
(c : P -> CONT D R) :
is_continuous (P1 := P) (P2 := EV) rr ->
is_continuous (P1 := P) (P2 := KD) c ->
is_continuous (P1 := P) (P2 := R) (fun p => core_S (rr p) h (c p)).
Proof.
intros Hr Hc.
apply (comp_is_continuous (P1 := P) (P2 := PROD_DCPO Y KD) (P3 := R)
  Cont.eval (fun p => (fonc SC (ccomp (rr p) h) : CONT KD R, c p))
  (Cont.eval_is_continuous (A := KD) (B := R))).
apply (pairing_is_continuous P Y KD); [ | exact Hc].
apply (comp_is_continuous (P1 := P) (P2 := CONT_DCPO KD CM) (P3 := CM)
  (fonc SC) (fun p => ccomp (rr p) h) (cont SC)).
exact (comp_is_continuous (P1 := P) (P2 := EV) (P3 := CONT_DCPO KD Y)
  (fun r => ccomp r h) rr (ccomp_cont_r h) Hr).
Qed.

Lemma core_S_cont_h (r : CONT TT Y) (c : CONT D R) :
is_continuous (P1 := HD) (P2 := R) (fun h => core_S r h c).
Proof.
exact (comp_is_continuous (P1 := HD) (P2 := CM) (P3 := R)
  (fun y : CONT KD R => fonc y c) (fun h => fonc SC (ccomp r h))
  (eval_at_continuous KD R c)
  (comp_is_continuous (P1 := HD) (P2 := CONT_DCPO KD CM) (P3 := CM)
     (fonc SC) (fun h => ccomp r h) (cont SC)
     (ccomp_continuous_arg KD TT Y r))).
Qed.

(* one step of the denotation, given the label and the subtrees *)
Definition brv_S (r : CONT TT Y) (l : LabS) (K : CONT PosS PR)
(kappa : CONT D R) : R :=
match l with
| existT _ o v =>
    match o return LabF SA LT D o -> R with
    | None => fun x => fonc kappa x
    | Some x =>
        match x return LabF SA LT D (Some x) -> R with
        | inl c =>
            match c return LabF SA LT D (Some (inl c)) -> R with
            | Callcc => fun h => core_S r h (kont r (kd K) kappa)
            | Abort => fun o => o
            end
        | inr a => fun u => tauAp a u (subk r K kappa a)
        end
    end v
end.

Definition Gv_S (r : CONT TT Y) (lo : LIFT LabS) (K : CONT PosS PR)
(kappa : CONT D R) : R :=
match lo with
| lift l => brv_S r l K kappa
| lbot => @bot R
end.

Lemma Gv_S_cont_kappa (r : CONT TT Y) (lo : LIFT LabS) (K : CONT PosS PR) :
is_continuous (P1 := KD) (P2 := R) (Gv_S r lo K).
Proof.
destruct lo as [([[[ | ] | a] | ] & v) | ]; cbn [Gv_S brv_S].
- exact (core_S_gen KD v (fun _ => r) (kont r (kd K))
    (cst_is_continuous (P1 := KD) (P2 := EV) r)
    (kont_cont_kappa r (kd K))).
- apply (cst_is_continuous (P1 := KD) (P2 := R)).
- exact (comp_is_continuous (P1 := KD) (P2 := CONT_DCPO (BT (inr a)) R)
    (P3 := R) (tauAp a v) (fun kappa => subk r K kappa a)
    (tauAp_cont_c a v) (subk_cont_kappa r K a)).
- exact (eval_at_continuous D R v).
- apply (cst_is_continuous (P1 := KD) (P2 := R)).
Qed.

Lemma brv_S_cont_K (r : CONT TT Y) (l : LabS) (kappa : CONT D R) :
is_continuous (P1 := CONT_DCPO PosS PR) (P2 := R)
  (fun K => brv_S r l K kappa).
Proof.
destruct l as ([[[ | ] | a] | ] & v); cbn [brv_S].
- exact (core_S_gen (CONT_DCPO PosS PR) v (fun _ => r)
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

Lemma brv_S_cont_l (r : CONT TT Y) (K : CONT PosS PR) (kappa : CONT D R) :
is_continuous (P1 := LabS) (P2 := R) (fun l => brv_S r l K kappa).
Proof.
apply (sg_case_continuous (option SA) (LabF SA LT D) R).
intros [[[ | ] | a] | ]; unfold sg; cbn [brv_S].
- exact (core_S_cont_h r (kont r (kd K) kappa)).
- exact (id_is_continuous (P := R)).
- exact (tauAp_cont_u a (subk r K kappa a)).
- exact (cont kappa).
Qed.

Local Abbreviation GD := (PROD_DCPO (LIFT_DCPO LabS) (CONT_DCPO PosS PR)).

Lemma Gv_S_cont_pair (r : CONT TT Y) (kappa : CONT D R) :
is_continuous (P1 := GD) (P2 := R)
  (fun c : LIFT LabS * CONT PosS PR => Gv_S r (fst c) (snd c) kappa).
Proof.
apply (argwise_continuous (A := LIFT_DCPO LabS) (B := CONT_DCPO PosS PR)
  (C := R) (fun c => Gv_S r (fst c) (snd c) kappa)).
- intros [l | ].
  + exact (brv_S_cont_K r l kappa).
  + exact (cst_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := R)
      (@bot R)).
- intro K.
  exact (sext_continuous LabS R (fun l => brv_S r l K kappa)
    (brv_S_cont_l r K kappa)).
Qed.

Lemma Gv_S_cont_t (r : CONT TT Y) (kappa : CONT D R) :
is_continuous (P1 := TT) (P2 := R)
  (fun t => Gv_S r (RTS (ofT t)) (kidK (ofT t)) kappa).
Proof.
apply (comp_is_continuous (P1 := TT) (P2 := GD) (P3 := R)
  (fun c : LIFT LabS * CONT PosS PR => Gv_S r (fst c) (snd c) kappa)
  (fun t : TT => (RTS (ofT t), kidK (ofT t))) (Gv_S_cont_pair r kappa)).
apply (pairing_is_continuous TT (LIFT_DCPO LabS) (CONT_DCPO PosS PR)).
- exact (comp_is_continuous (P1 := TT) (P2 := PR) (P3 := LIFT_DCPO LabS)
    RTS ofT
    (Root_continuous SA LT BT D)
    (cont ofTC)).
- exact (comp_is_continuous (P1 := TT) (P2 := PR)
    (P3 := CONT_DCPO PosS PR) kidK ofT kidK_continuous (cont ofTC)).
Qed.

Lemma Gv_S_cont_r (lo : LIFT LabS) (K : CONT PosS PR) (kappa : CONT D R) :
is_continuous (P1 := EV) (P2 := R) (fun r => Gv_S r lo K kappa).
Proof.
destruct lo as [([[[ | ] | a] | ] & v) | ]; cbn [Gv_S brv_S].
- exact (core_S_gen EV v (fun r => r) (fun r => kont r (kd K) kappa)
    (id_is_continuous (P := EV)) (kont_cont_r (kd K) kappa)).
- apply (cst_is_continuous (P1 := EV) (P2 := R)).
- exact (comp_is_continuous (P1 := EV) (P2 := CONT_DCPO (BT (inr a)) R)
    (P3 := R) (tauAp a v) (fun r => subk r K kappa a)
    (tauAp_cont_c a v) (subk_cont_r K kappa a)).
- apply (cst_is_continuous (P1 := EV) (P2 := R)).
- apply (cst_is_continuous (P1 := EV) (P2 := R)).
Qed.

Definition PhiY_S (r : CONT TT Y) (t : TT) : CONT KD R :=
@Build_CONT KD R (Gv_S r (RTS (ofT t)) (kidK (ofT t)))
  (Gv_S_cont_kappa r (RTS (ofT t)) (kidK (ofT t))).

Lemma PhiY_S_cont (r : CONT TT Y) :
is_continuous (P1 := TT) (P2 := Y) (PhiY_S r).
Proof.
apply (into_cont TT KD R). intro kappa. exact (Gv_S_cont_t r kappa).
Qed.

Definition PhiC_S (r : CONT TT Y) : CONT TT Y :=
@Build_CONT TT Y (PhiY_S r) (PhiY_S_cont r).

Lemma PhiC_S_continuous : is_continuous (P1 := EV) (P2 := EV) PhiC_S.
Proof.
apply (into_cont EV TT Y). intro t.
apply (into_cont EV KD R (fun r => PhiY_S r t)). intro kappa.
exact (Gv_S_cont_r (RTS (ofT t)) (kidK (ofT t)) kappa).
Qed.


Definition evC_S : CONT TT Y := ffix (X := EVC) PhiC_S.

Definition evT_S (t : TT) (kappa : CONT D R) : R := fonc (fonc evC_S t) kappa.

Definition ev_S (m : PR) (kappa : CONT D R) : R := evT_S (toT m) kappa.

Lemma evT_S_eq (t : TT) (kappa : CONT D R) :
evT_S t kappa = Gv_S evC_S (RTS (ofT t)) (kidK (ofT t)) kappa.
Proof.
exact (f_equal (fun c : CONT TT Y => fonc (fonc c t) kappa)
  (eq_sym (ffix_fixpoint_eq (X := EVC) PhiC_S PhiC_S_continuous))).
Qed.

Lemma ev_S_pure (x : D) (kappa : CONT D R) :
ev_S (pure ST D x) kappa = fonc kappa x.
Proof.
unfold ev_S. rewrite evT_S_eq, gas_of_tree, (CallccKGen.rootP D ansA A2 GL2 GB2).
reflexivity.
Qed.

Lemma ev_S_abort (o : R) (kappa : CONT D R) : ev_S (abortK o) kappa = o.
Proof.
unfold ev_S, abortK, CallccKGen.abortK.
rewrite evT_S_eq, gas_of_tree, (CallccKGen.rootS D ansA A2 GL2 GB2).
reflexivity.
Qed.

Lemma ev_S_E_node (a : A2) (u : LT (inr a)) (k : CONT (BT (inr a)) PR)
(kappa : CONT D R) :
ev_S (impureC ST D (inr a) u k) kappa =
tauAp a u (CallccKGen.kontE D ansA A2 GL2 GB2 evC_S a k kappa).
Proof.
unfold ev_S at 1. rewrite evT_S_eq, gas_of_tree, (CallccKGen.rootS D ansA A2 GL2 GB2).
cbn [lop sg Gv_S brv_S]. rewrite (CallccKGen.subk_node D ansA A2 GL2 GB2).
reflexivity.
Qed.

Lemma ev_S_callcc (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
ev_S (callccK h k) kappa = core_S evC_S h (kont evC_S k kappa).
Proof.
unfold ev_S at 1. rewrite evT_S_eq, gas_of_tree. unfold callccK, CallccKGen.callccK.
rewrite (CallccKGen.rootS D ansA A2 GL2 GB2). cbn [lop sg Gv_S brv_S].
rewrite (CallccKGen.kd_node D ansA A2 GL2 GB2). reflexivity.
Qed.

(* with the continuation that returns *)
Lemma kont_S_ret (kappa : CONT D R) : kont evC_S (fret ST D) kappa = kappa.
Proof.
apply CONT_equal. extensionality d. exact (ev_S_pure d kappa).
Qed.

Local Abbreviation toTC := (gfoldTC SA GL GB D).
Local Abbreviation LabSS := (Lab SA LT D).
Local Abbreviation at2_cont := (CallccKGen.at2_cont D ansA A2 GL2 GB2).
Local Abbreviation tauAp_mono := (CallccKGen.tauAp_mono D ansA A2 GL2 GB2 tauE).
Local Abbreviation kontE := (CallccKGen.kontE D ansA A2 GL2 GB2).

Lemma ev_S_fbot (kappa : CONT D R) : ev_S (fbot ST D) kappa = @bot R.
Proof.
unfold ev_S. rewrite evT_S_eq, gas_of_tree, (CallccKGen.rootS_bot D ansA A2 GL2 GB2).
reflexivity.
Qed.

Lemma ev_S_abort_node (o : R) (k : CONT EmptyB PR) (kappa : CONT D R) :
ev_S (impureC ST D (inl Abort) o k) kappa = o.
Proof.
unfold ev_S. rewrite evT_S_eq, gas_of_tree, (CallccKGen.rootS D ansA A2 GL2 GB2).
reflexivity.
Qed.

Lemma core_S_mono (r r' : CONT TT Y) (h : CONT KD TT) (c c' : CONT D R) :
ord (p := EV) r r' -> (forall d, ord (p := R) (fonc c d) (fonc c' d)) ->
ord (p := R) (core_S r h c) (core_S r' h c').
Proof.
intros Hr Hc. unfold core_S.
apply (trans (p := R) _ (fonc (fonc SC (ccomp r' h) : CONT KD R) c)).
- assert (H1 : ord (p := CONT_DCPO KD Y) (ccomp r h) (ccomp r' h)).
  { intro c0. exact (Hr (fonc h c0)). }
  exact (continuous_implies_monotonic _ (cont SC) _ _ H1 c).
- exact (continuous_implies_monotonic _ (cont (fonc SC (ccomp r' h) : CONT KD R)) _ _ Hc).
Qed.

(* one step of the denotation, on each kind of program *)
Section Steps.

Variable phi : CONT TT Y.

Lemma stp_S (m : PR) (kappa : CONT D R) :
fonc (fonc (PhiC_S phi) (toT m)) kappa = Gv_S phi (RTS m) (kidK m) kappa.
Proof.
change (Gv_S phi (RTS (ofT (toT m))) (kidK (ofT (toT m))) kappa =
  Gv_S phi (RTS m) (kidK m) kappa).
now rewrite gas_of_tree.
Qed.

Lemma stp_S_bot (kappa : CONT D R) :
fonc (fonc (PhiC_S phi) (toT (fbot ST D))) kappa = @bot R.
Proof.
rewrite stp_S, (CallccKGen.rootS_bot D ansA A2 GL2 GB2). reflexivity.
Qed.

Lemma stp_S_pure (x : D) (kappa : CONT D R) :
fonc (fonc (PhiC_S phi) (toT (pure ST D x))) kappa = fonc kappa x.
Proof.
rewrite stp_S, (CallccKGen.rootP D ansA A2 GL2 GB2). reflexivity.
Qed.

Lemma stp_S_abort (o : R) (k : CONT EmptyB PR) (kappa : CONT D R) :
fonc (fonc (PhiC_S phi) (toT (impureC ST D (inl Abort) o k))) kappa = o.
Proof.
rewrite stp_S, (CallccKGen.rootS D ansA A2 GL2 GB2). reflexivity.
Qed.

Lemma stp_S_callcc (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
fonc (fonc (PhiC_S phi) (toT (impureC ST D (inl Callcc) h k))) kappa =
core_S phi h (kont phi k kappa).
Proof.
rewrite stp_S, (CallccKGen.rootS D ansA A2 GL2 GB2). cbn [lop sg Gv_S brv_S].
rewrite (CallccKGen.kd_node D ansA A2 GL2 GB2). reflexivity.
Qed.

Lemma stp_S_E (a : A2) (u : LT (inr a)) (k : CONT (BT (inr a)) PR)
(kappa : CONT D R) :
fonc (fonc (PhiC_S phi) (toT (impureC ST D (inr a) u k))) kappa =
tauAp a u (kontE phi a k kappa).
Proof.
rewrite stp_S, (CallccKGen.rootS D ansA A2 GL2 GB2). cbn [lop sg Gv_S brv_S].
rewrite (CallccKGen.subk_node D ansA A2 GL2 GB2). reflexivity.
Qed.

End Steps.

Lemma ev_S_callcc_core (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
ev_S (impureC ST D (inl Callcc) h k) kappa = core_S evC_S h (kont evC_S k kappa).
Proof.
exact (ev_S_callcc h k kappa).
Qed.

Lemma evC_S_fix : PhiC_S evC_S = evC_S.
Proof.
exact (ffix_fixpoint_eq (X := EVC) PhiC_S PhiC_S_continuous).
Qed.

Lemma PhiC_S_mono (phi psi : CONT TT Y) :
ord (p := EV) phi psi -> ord (p := EV) (PhiC_S phi) (PhiC_S psi).
Proof.
exact (continuous_implies_monotonic _ PhiC_S_continuous phi psi).
Qed.

Lemma below_adm_S : admissible (X := EV) (fun phi => ord (p := EV) phi evC_S).
Proof.
exact (admissible_le (X := EV) (Y := EV) (fun phi => phi) evC_S
  (id_is_continuous (P := EV))).
Qed.

(* the approximations of ev_S, on a bind *)
Definition P1_S (phi : CONT TT Y) : Prop :=
ord (p := EV) phi evC_S /\
forall (m : PR) (g : CONT D PR) (kappa : CONT D R),
  ord (p := R) (fonc (fonc phi (toT (fbind m g))) kappa)
    (ev_S m (kont evC_S g kappa)).

Definition P2_S (phi : CONT TT Y) : Prop :=
ord (p := EV) phi evC_S /\
forall (m : PR) (g : CONT D PR) (kappa : CONT D R),
  ord (p := R) (fonc (fonc phi (toT m)) (kont evC_S g kappa))
    (ev_S (fbind m g) kappa).

Lemma P1_S_adm : admissible (X := EV) P1_S.
Proof.
apply (admissible_and EV); [exact below_adm_S | ].
apply (admissible_forall (X := EV)). intro m.
apply (admissible_forall (X := EV)). intro g.
apply (admissible_forall (X := EV)). intro kappa.
exact (admissible_le (X := EV) (Y := R) _ _
  (at2_cont (toT (fbind m g)) kappa)).
Qed.

Lemma P2_S_adm : admissible (X := EV) P2_S.
Proof.
apply (admissible_and EV); [exact below_adm_S | ].
apply (admissible_forall (X := EV)). intro m.
apply (admissible_forall (X := EV)). intro g.
apply (admissible_forall (X := EV)). intro kappa.
exact (admissible_le (X := EV) (Y := R) _ _
  (at2_cont (toT m) (kont evC_S g kappa))).
Qed.

Lemma P1_S_step (phi : CONT TT Y) : P1_S phi -> P1_S (PhiC_S phi).
Proof.
intros (Hle & IH).
assert (Hle' : ord (p := EV) (PhiC_S phi) evC_S).
{ rewrite <- evC_S_fix. now apply PhiC_S_mono. }
split; [exact Hle' | ].
intros m g kappa.
destruct (itree_cases ST D m) as [E | [(x & E) | (a & u & k & E)]]; subst m.
- rewrite fbind_fbot, stp_S_bot. apply (@bot_least R).
- rewrite fbind_pure, ev_S_pure. exact (Hle' (toT (fonc g x)) kappa).
- rewrite fbind_impureC. destruct a as [[ | ] | a].
  + rewrite stp_S_callcc, ev_S_callcc_core.
    apply core_S_mono; [exact Hle | ].
    intro d. exact (IH (fonc k d) g kappa).
  + rewrite stp_S_abort, ev_S_abort_node. apply (refl (p := R)).
  + rewrite stp_S_E, ev_S_E_node. apply tauAp_mono.
    intro b. exact (IH (fonc k b) g kappa).
Qed.

Lemma P2_S_step (phi : CONT TT Y) : P2_S phi -> P2_S (PhiC_S phi).
Proof.
intros (Hle & IH).
assert (Hle' : ord (p := EV) (PhiC_S phi) evC_S).
{ rewrite <- evC_S_fix. now apply PhiC_S_mono. }
split; [exact Hle' | ].
intros m g kappa.
destruct (itree_cases ST D m) as [E | [(x & E) | (a & u & k & E)]]; subst m.
- rewrite stp_S_bot. apply (@bot_least R).
- rewrite stp_S_pure, fbind_pure. apply (refl (p := R)).
- rewrite fbind_impureC. destruct a as [[ | ] | a].
  + rewrite stp_S_callcc, ev_S_callcc_core.
    apply core_S_mono; [exact Hle | ].
    intro d. exact (IH (fonc k d) g kappa).
  + rewrite stp_S_abort, ev_S_abort_node. apply (refl (p := R)).
  + rewrite stp_S_E, ev_S_E_node. apply tauAp_mono.
    intro b. exact (IH (fonc k b) g kappa).
Qed.

(* ev_S maps the bind of programs to the bind of the continuation monad *)
Theorem ev_S_bind (m : PR) (g : CONT D PR) (kappa : CONT D R) :
ev_S (fbind m g) kappa = ev_S m (kont evC_S g kappa).
Proof.
apply (antisym (p := R)).
- assert (H : P1_S evC_S).
  { apply (ffix_ind (X := EVC) PhiC_S P1_S).
    - exact (continuous_implies_monotonic _ PhiC_S_continuous).
    - exact P1_S_adm.
    - split; [exact (CallccKGen.ev_bot_least D ansA A2 GL2 GB2 evC_S) | ].
      intros. apply (@bot_least R).
    - exact P1_S_step. }
  exact (proj2 H m g kappa).
- assert (H : P2_S evC_S).
  { apply (ffix_ind (X := EVC) PhiC_S P2_S).
    - exact (continuous_implies_monotonic _ PhiC_S_continuous).
    - exact P2_S_adm.
    - split; [exact (CallccKGen.ev_bot_least D ansA A2 GL2 GB2 evC_S) | ].
      intros. apply (@bot_least R).
    - exact P2_S_step. }
  exact (proj2 H m g kappa).
Qed.

(* the interpretation of the two effects, with SC for Callcc *)
Definition evK_S (k : CONT D PR) : CONT D CM := ccomp evC_S (ccomp toTC k).

Lemma inner_evK_S (k : CONT D PR) (kappa : CONT D R) :
@inner RV D D (evK_S k) kappa = kont evC_S k kappa.
Proof.
apply CONT_equal. reflexivity.
Qed.

Theorem ev_S_callcc_bind (h : CONT KD TT) (k : CONT D PR) :
(fonc evC_S (toT (callccK h k)) : CONT KD R) =
@cont_bind RV D D (fonc SC (ccomp evC_S h)) (evK_S k).
Proof.
apply CONT_equal. extensionality kappa.
change (ev_S (callccK h k) kappa =
  fonc (fonc SC (ccomp evC_S h) : CONT KD R) (@inner RV D D (evK_S k) kappa)).
rewrite inner_evK_S. apply ev_S_callcc.
Qed.

Definition callccM1_S (h : CONT KD TT) : CM := fonc SC (ccomp evC_S h).

Lemma callccM1_S_continuous : is_continuous (P1 := HD) (P2 := CM) callccM1_S.
Proof.
exact (comp_is_continuous (P1 := HD) (P2 := CONT_DCPO KD CM) (P3 := CM)
  (fonc SC) (fun h => ccomp evC_S h) (cont SC) (ccomp_continuous_arg KD TT Y evC_S)).
Qed.

Definition cc_hd_S (a : ccop) : CONT (LT (inl a)) (NR (BT (inl a))) :=
match a as a' return CONT (LT (inl a')) (NR (BT (inl a'))) with
| Callcc => @Build_CONT HD CM callccM1_S callccM1_S_continuous
| Abort => @Build_CONT R (CONT_DCPO (CONT_DCPO EmptyB R) R)
    (CallccKGen.abortM1 D ansA A2 GL2 GB2)
    (CallccKGen.abortM1_continuous D ansA A2 GL2 GB2)
end.

Definition evM_S : MONAD_MORPHISM (G_monad SA GL GB D) NR :=
sum_interp ccop A2 (ccGL D ansA) (ccGB D) GL2 GB2 D NR cc_hd_S tauE.

Local Abbreviation hd_S := (sum_hd ccop A2 (ccGL D ansA) (ccGB D) GL2 GB2 D NR cc_hd_S tauE).

Lemma ev_S_node (a : SA) (u : LT a) (k : CONT (BT a) PR) :
(fonc evC_S (toT (impureC ST D a u k)) : CONT KD R) =
bind NR (BT a) D (fonc (hd_S a) u) (ccomp evC_S (ccomp toTC k)).
Proof.
destruct a as [[ | ] | a].
- exact (ev_S_callcc_bind u k).
- apply CONT_equal. extensionality kappa. exact (ev_S_abort_node u k kappa).
- apply CONT_equal. extensionality kappa.
  etransitivity; [exact (ev_S_E_node a u k kappa) | ].
  apply (f_equal (tauAp a u)). apply CONT_equal. reflexivity.
Qed.

(* ev_S is the interpretation given by SC and tauE *)
Theorem evM_S_ev (m : PR) : (evM_S D m : CONT KD R) = fonc evC_S (toT m).
Proof.
symmetry.
apply (interp_unique_at SA LT BT NR hd_S D (ccomp evC_S toTC)).
- apply CONT_equal. extensionality kappa. exact (ev_S_fbot kappa).
- intro d. apply CONT_equal. extensionality kappa. exact (ev_S_pure d kappa).
- intros a u k. rewrite (CallccKGen.vis_impureC D ansA A2 GL2 GB2).
  etransitivity; [exact (ev_S_node a u (ccomp k (sgC SA BT a))) | ].
  f_equal. apply CONT_equal. reflexivity.
Qed.

Corollary evM_S_ev_at (m : PR) (kappa : CONT D R) :
fonc (evM_S D m : CONT KD R) kappa = ev_S m kappa.
Proof.
now rewrite evM_S_ev.
Qed.

Lemma evM_S_ext (m1 m2 : PR) :
(forall kappa, ev_S m1 kappa = ev_S m2 kappa) -> evM_S D m1 = evM_S D m2.
Proof.
intro H.
change (@eq (CONT KD R) (evM_S D m1) (evM_S D m2)).
rewrite !evM_S_ev. apply CONT_equal. extensionality kappa. exact (H kappa).
Qed.

(* if SC satisfies the two equations, so does ev_S on trees *)
Section Laws.

Hypothesis law1 : forall m : CM,
  fonc SC (Build_CONT KD CM (fun _ => m) (cst_is_continuous m)) = m.
Hypothesis law2 : forall m : CM,
  fonc SC (CallccK.esc_bodyk D RV m) = m.

Theorem evM_S_cc_eqn (E : DCPO) (m1 m2 : G_monad SA GL GB D E) :
CallccKGen.cc_eqn D ansA A2 GL2 GB2 E m1 m2 -> evM_S E m1 = evM_S E m2.
Proof.
intro H.
destruct H as [h m Hh | h m Hh]; apply evM_S_ext; intro kappa;
  rewrite (CallccKGen.ccT_callccK D ansA A2 GL2 GB2), ev_S_callcc, kont_S_ret;
  unfold core_S.
- assert (E : ccomp evC_S h =
    Build_CONT KD CM (fun _ => fonc evC_S (toT m)) (cst_is_continuous _)).
  { apply CONT_equal. extensionality c.
    change (fonc evC_S (fonc h c) = fonc evC_S (toT m)). now rewrite Hh. }
  rewrite E, law1. reflexivity.
- assert (E : ccomp evC_S h = CallccK.esc_bodyk D RV (fonc evC_S (toT m))).
  { apply CONT_equal. extensionality c. apply CONT_equal. extensionality q.
    change (fonc (fonc evC_S (fonc h c) : CONT KD R) q =
      fonc (fonc evC_S (toT m) : CONT KD R)
        (@inner RV D D (CallccK.abortk D RV c) q)).
    rewrite Hh.
    change (ev_S (fbind m (thrk c)) q =
      ev_S m (@inner RV D D (CallccK.abortk D RV c) q)).
    rewrite ev_S_bind. f_equal.
    apply CONT_equal. extensionality d.
    exact (ev_S_abort_node (fonc c d) emptyK q). }
  rewrite E, law2. reflexivity.
Qed.

Theorem cc_cong_S_sound (E : DCPO) (m1 m2 : G_monad SA GL GB D E) :
CallccKGen.cc_cong D ansA A2 GL2 GB2 E m1 m2 -> evM_S E m1 = evM_S E m2.
Proof.
exact (@cong_sound (G_monad SA GL GB D) (CallccKGen.cc_eqn D ansA A2 GL2 GB2)
  NR evM_S evM_S_cc_eqn E m1 m2).
Qed.

Corollary cc_cong_S_ev (m1 m2 : PR) (kappa : CONT D R) :
CallccKGen.cc_cong D ansA A2 GL2 GB2 D m1 m2 -> ev_S m1 kappa = ev_S m2 kappa.
Proof.
intro H. rewrite <- !evM_S_ev_at. now rewrite (cc_cong_S_sound D m1 m2 H).
Qed.

End Laws.

End Sem.
