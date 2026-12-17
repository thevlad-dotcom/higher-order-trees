(* Call/cc: its equations and its conditional equation; soundness and completeness. *)
From Stdlib Require Import FunctionalExtensionality.
From HO Require Import CondEq CallccKGen CallccKComplete CallccKOps.

Unset Implicit Arguments.

Section CallccCond.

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
Local Abbreviation toT := (gof_tree SA GL GB D).
Local Abbreviation ofT := (gas_tree SA GL GB D).
Local Abbreviation R := (pob ansA TP).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation TM := (G_monad SA GL GB D).
Local Abbreviation NR := (CallccKGen.NR D ansA A2 GL2 GB2).
Local Abbreviation ccT := (CallccKGen.ccT D ansA A2 GL2 GB2).
Local Abbreviation thrk := (CallccKGen.thrk D ansA A2 GL2 GB2).
Local Abbreviation abortK := (CallccKGen.abortK D ansA A2 GL2 GB2).
Local Abbreviation abortKC := (CallccKGen.abortKC D ansA A2 GL2 GB2).

Variable tauE : forall a : A2, CONT (LT (inr a)) (NR (BT (inr a))).

Local Abbreviation tauAp := (CallccKGen.tauAp D ansA A2 GL2 GB2 tauE).
Local Abbreviation ev := (CallccKGen.ev D ansA A2 GL2 GB2 tauE).
Local Abbreviation evM := (CallccKGen.evM D ansA A2 GL2 GB2 tauE).
Local Abbreviation evM_ext := (CallccKGen.evM_ext D ansA A2 GL2 GB2 tauE).
Local Abbreviation evM_ev_at := (CallccKGen.evM_ev_at D ansA A2 GL2 GB2 tauE).

(* the equations of call/cc, (1) to (5) *)
Inductive cceqs : forall E : DCPO, TM E -> TM E -> Prop :=
| cceq1 : forall (h : CONT KD TP) (m : PR),
    (forall k, fonc h k = toT m) -> cceqs D (ccT h) m
| cceq2 : forall (h : CONT KD TP) (m : PR),
    (forall k, fonc h k = toT (fbind m (thrk k))) -> cceqs D (ccT h) m
| cceq3 : forall (h : CONT KD TP) (c : CONT D R),
    cceqs D (fbind (ccT h) (thrk c)) (fbind (ofT (fonc h c)) (thrk c))
| cceq4 : cceqs D (abortK (@bot R)) (fbot ST D)
| cceq5 : forall (a : A2) (u : LT (inr a)) (f : CONT (BT (inr a)) R),
    cceqs D (impureC ST D (inr a) u (ccomp abortKC f)) (abortK (tauAp a u f)).

(* the conditional equation: congruent bodies give congruent call/cc *)
Definition ccbody (h h' : CONT KD TT) : CEQ TM :=
@Build_CEQ TM KD (fun _ => D)
  (fun k => ofT (fonc h k) : TM D) (fun k => ofT (fonc h' k) : TM D)
  D (ccT h : TM D) (ccT h' : TM D).

(* the conditional equations of call/cc *)
Inductive cccond : CEQ TM -> Prop :=
| cccond_eq : forall E m1 m2, cceqs E m1 m2 -> cccond (plain TM E m1 m2)
| cccond_body : forall h h', cccond (ccbody h h').

(* the congruence of call/cc *)
Definition cccong := condcong TM cccond.

(* the equations hold in the denotation *)
Lemma cceqs_sound (E : DCPO) (m1 m2 : TM E) :
cceqs E m1 m2 -> evM E m1 = evM E m2.
Proof.
intro H. destruct H as [h m Hh | h m Hh | h c | | a u f].
- apply evM_ext. intro kappa.
  rewrite (ev_ccT D ansA A2 GL2 GB2 tauE), Hh,
    <- (ev_ofT D ansA A2 GL2 GB2 tauE), gas_of_tree.
  reflexivity.
- apply (ccO_sound D ansA A2 GL2 GB2 tauE). now apply ccO_eq2.
- apply (ccO_sound D ansA A2 GL2 GB2 tauE). apply ccO_capt.
- apply (ccO_sound D ansA A2 GL2 GB2 tauE). apply ccO_abort_bot.
- apply (ccO_sound D ansA A2 GL2 GB2 tauE). apply ccO_op.
Qed.

(* bodies with the same denotation give call/cc with the same denotation *)
Lemma ccbody_sound (h h' : CONT KD TT) :
(forall k, evM D (ofT (fonc h k)) = evM D (ofT (fonc h' k))) ->
evM D (ccT h) = evM D (ccT h').
Proof.
intro H. apply evM_ext. intro kappa.
rewrite !(ev_ccT D ansA A2 GL2 GB2 tauE), <- !(ev_ofT D ansA A2 GL2 GB2 tauE),
  <- !evM_ev_at.
now rewrite H.
Qed.

(* the conditional equations hold in the denotation *)
Lemma cccond_sound (c : CEQ TM) : cccond c ->
(forall i, evM (ceP TM c i) (cePl TM c i) = evM (ceP TM c i) (cePr TM c i)) ->
evM (ceC TM c) (ceCl TM c) = evM (ceC TM c) (ceCr TM c).
Proof.
intros Hc H. destruct Hc as [E m1 m2 He | h h'].
- now apply cceqs_sound.
- exact (ccbody_sound h h' H).
Qed.

(* soundness *)
Theorem cccong_sound (E : DCPO) (m1 m2 : TM E) :
cccong E m1 m2 -> evM E m1 = evM E m2.
Proof.
apply (condcong_sound TM cccond NR evM). exact cccond_sound.
Qed.

(* the equations of call/cc relate their two sides *)
Lemma cccong_eq (E : DCPO) (m1 m2 : TM E) : cceqs E m1 m2 -> cccong E m1 m2.
Proof.
intro H. apply condcong_plain. now apply cccond_eq.
Qed.

(* the complete congruence of the earlier development is contained in it *)
Lemma ccO_cccong (E : DCPO) (m1 m2 : TM E) :
ccO D ansA A2 GL2 GB2 tauE E m1 m2 -> cccong E m1 m2.
Proof.
intro H.
induction H as [h m Hh | h c | | a u f | h h' _ IH | E m | E m1 m2 _ IH |
  E m1 m2 m3 _ IH1 _ IH2 | E F m1 m2 f1 f2 _ IHm _ IHf |
  E S1 S2 Hd1 Hd2 Rel _ IH H1 H2].
- apply cccong_eq. now apply cceq2.
- apply cccong_eq. apply cceq3.
- apply cccong_eq. apply cceq4.
- apply cccong_eq. apply cceq5.
- exact (condcong_cond TM cccond (ccbody h h') (cccond_body h h') IH).
- apply condcong_refl.
- now apply condcong_sym.
- now apply (condcong_trans TM cccond E m1 m2 m3).
- now apply condcong_bind.
- now apply (condcong_lub TM cccond E S1 S2 Hd1 Hd2 Rel).
Qed.

(* the congruence of equations 1 and 2 alone is contained in it *)
Lemma cc_cong_cccong (E : DCPO) (m1 m2 : TM E) :
CallccKGen.cc_cong D ansA A2 GL2 GB2 E m1 m2 -> cccong E m1 m2.
Proof.
intro H.
induction H as [E m1 m2 HR | E m | E m1 m2 _ IH | E m1 m2 m3 _ IH1 _ IH2 |
  E F m1 m2 f1 f2 _ IHm _ IHf | E S1 S2 Hd1 Hd2 Rel _ IH H1 H2].
- destruct HR as [h m Hh | h m Hh]; apply cccong_eq;
    [now apply cceq1 | now apply cceq2].
- apply condcong_refl.
- now apply condcong_sym.
- now apply (condcong_trans TM cccond E m1 m2 m3).
- now apply condcong_bind.
- now apply (condcong_lub TM cccond E S1 S2 Hd1 Hd2 Rel).
Qed.

(* every tree is congruent to call/cc of a body that aborts with its denotation *)
Theorem cccong_normal (m : PR) :
cccong D m (ccT (nbodyO D ansA A2 GL2 GB2 tauE m)).
Proof.
apply ccO_cccong. apply (ccO_normal D ansA A2 GL2 GB2 tauE).
Qed.

(* completeness: trees with the same denotation are congruent *)
Theorem cccong_iff_ev (m1 m2 : PR) :
cccong D m1 m2 <-> forall kappa, ev m1 kappa = ev m2 kappa.
Proof.
split.
- intros H kappa. rewrite <- !evM_ev_at. now rewrite (cccong_sound D m1 m2 H).
- intro H. apply ccO_cccong.
  now apply (ccO_iff_ev D ansA A2 GL2 GB2 tauE).
Qed.

End CallccCond.
