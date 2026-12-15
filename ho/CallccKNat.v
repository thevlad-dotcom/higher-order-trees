(* (B) replaced by equation 1 and naturality for contexts that end with a abort. *)
From Stdlib Require Import FunctionalExtensionality.
From HO Require Import CallccKGen CallccKDeep CallccKComplete CallccKOps.

Unset Implicit Arguments.

Section Ops.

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
Local Abbreviation toTC := (gfoldTC SA GL GB D).
Local Abbreviation R := (pob ansA TP).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation HD := (CONT_DCPO KD TT).
Local Abbreviation TM := (G_monad SA GL GB D).
Local Abbreviation NR := (CallccKGen.NR D ansA A2 GL2 GB2).
Local Abbreviation ccT := (CallccKGen.ccT D ansA A2 GL2 GB2).
Local Abbreviation thrk := (CallccKGen.thrk D ansA A2 GL2 GB2).
Local Abbreviation abortK := (CallccKGen.abortK D ansA A2 GL2 GB2).
Local Abbreviation abortKC := (CallccKGen.abortKC D ansA A2 GL2 GB2).
Local Abbreviation emptyK := (CallccKGen.emptyK D ansA A2 GL2 GB2).

Local Abbreviation tauT := (forall a : A2, CONT (LT (inr a)) (NR (BT (inr a)))).

Section WithTau.

Variable tauE : tauT.

Local Abbreviation tauAp := (CallccKGen.tauAp D ansA A2 GL2 GB2 tauE).
Local Abbreviation ev := (CallccKGen.ev D ansA A2 GL2 GB2 tauE).
Local Abbreviation evT := (CallccKGen.evT D ansA A2 GL2 GB2 tauE).
Local Abbreviation evC := (CallccKGen.evC D ansA A2 GL2 GB2 tauE).
Local Abbreviation evM := (CallccKGen.evM D ansA A2 GL2 GB2 tauE).
Local Abbreviation evM_ext := (CallccKGen.evM_ext D ansA A2 GL2 GB2 tauE).
Local Abbreviation evM_ev_at := (CallccKGen.evM_ev_at D ansA A2 GL2 GB2 tauE).

(* the constant body k |-> h c >>= abort c *)
Definition natB (h : CONT KD TT) (c : CONT D R) : CONT KD TT :=
cstC KD TT (toT (fbind (ofT (fonc h c)) (thrk c))).

(* (B) replaced by equation 1 and naturality for contexts that end with a abort *)
Inductive ccN : forall E : DCPO, TM E -> TM E -> Prop :=
| ccN_eq1 : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT m) ->
    ccN D (ccT h) m
| ccN_eq2 : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT (fbind m (thrk k))) ->
    ccN D (ccT h) m
| ccN_nat : forall (h : CONT KD TT) (c : CONT D R),
    ccN D (fbind (ccT h) (thrk c)) (ccT (natB h c))
| ccN_abort_bot : ccN D (abortK (@bot R)) (fbot ST D)
| ccN_op : forall (a : A2) (u : LT (inr a)) (f : CONT (BT (inr a)) R),
    ccN D (impureC ST D (inr a) u (ccomp abortKC f)) (abortK (tauAp a u f))
| ccN_body : forall h h' : CONT KD TT,
    (forall k, ccN D (ofT (fonc h k)) (ofT (fonc h' k))) ->
    ccN D (ccT h) (ccT h')
| ccN_refl : forall E m, ccN E m m
| ccN_sym : forall E m1 m2, ccN E m1 m2 -> ccN E m2 m1
| ccN_trans : forall E m1 m2 m3, ccN E m1 m2 -> ccN E m2 m3 -> ccN E m1 m3
| ccN_bind : forall (E F : DCPO) (m1 m2 : TM E) (f1 f2 : CONT E (TM F)),
    ccN E m1 m2 -> (forall x, ccN F (fonc f1 x) (fonc f2 x)) ->
    ccN F (bind TM E F m1 f1) (bind TM E F m2 f2)
| ccN_lub : forall (E : DCPO) (S1 S2 : Setof (TM E))
    (Hd1 : is_directed (P := TM E) S1) (Hd2 : is_directed (P := TM E) S2)
    (Rel : TM E -> TM E -> Prop),
    (forall m m', Rel m m' -> ccN E m m') ->
    (forall m1, member S1 m1 -> exists m2, member S2 m2 /\ Rel m1 m2) ->
    (forall m2, member S2 m2 -> exists m1, member S1 m1 /\ Rel m2 m1) ->
    ccN E (lub (d := TM E) S1 Hd1) (lub (d := TM E) S2 Hd2).

Local Abbreviation cc := (ccO D ansA A2 GL2 GB2 tauE).

(* equation 1 holds in the complete congruence *)
Lemma ccO_eq1 (h : CONT KD TT) (m : PR) :
(forall k, fonc h k = toT m) -> cc D (ccT h) m.
Proof.
intro Hh. apply (proj2 (ccO_iff_ev D ansA A2 GL2 GB2 tauE (ccT h) m)).
intro kappa. rewrite (ev_ccT D ansA A2 GL2 GB2 tauE), Hh. reflexivity.
Qed.

(* the new rules are in the complete congruence *)
Theorem ccN_ccO (E : DCPO) (m1 m2 : TM E) : ccN E m1 m2 -> cc E m1 m2.
Proof.
intro H.
induction H as [h m Hh | h m Hh | h c | | a u f | h h' _ IH | E m | E m1 m2 _ IH |
  E m1 m2 m3 _ IH1 _ IH2 | E F m1 m2 f1 f2 _ IHm _ IHf |
  E S1 S2 Hd1 Hd2 Rel _ IH H1 H2].
- exact (ccO_eq1 h m Hh).
- exact (ccO_eq2 D ansA A2 GL2 GB2 tauE h m Hh).
- apply ccO_trans with (m2 := fbind (ofT (fonc h c)) (thrk c)).
  + exact (ccO_capt D ansA A2 GL2 GB2 tauE h c).
  + apply ccO_sym. apply ccO_eq1. intro k. reflexivity.
- exact (ccO_abort_bot D ansA A2 GL2 GB2 tauE).
- exact (ccO_op D ansA A2 GL2 GB2 tauE a u f).
- exact (ccO_body D ansA A2 GL2 GB2 tauE h h' IH).
- apply ccO_refl.
- apply ccO_sym. exact IH.
- exact (ccO_trans D ansA A2 GL2 GB2 tauE E m1 m2 m3 IH1 IH2).
- exact (ccO_bind D ansA A2 GL2 GB2 tauE E F m1 m2 f1 f2 IHm IHf).
- exact (ccO_lub D ansA A2 GL2 GB2 tauE E S1 S2 Hd1 Hd2 Rel IH H1 H2).
Qed.

(* (B) is derivable: naturality, then equation 1 *)
Theorem ccO_ccN (E : DCPO) (m1 m2 : TM E) : cc E m1 m2 -> ccN E m1 m2.
Proof.
intro H.
induction H as [h m Hh | h c | | a u f | h h' _ IH | E m | E m1 m2 _ IH |
  E m1 m2 m3 _ IH1 _ IH2 | E F m1 m2 f1 f2 _ IHm _ IHf |
  E S1 S2 Hd1 Hd2 Rel _ IH H1 H2].
- exact (ccN_eq2 h m Hh).
- apply ccN_trans with (m2 := ccT (natB h c)).
  + apply ccN_nat.
  + apply ccN_eq1. intro k. reflexivity.
- apply ccN_abort_bot.
- apply ccN_op.
- exact (ccN_body h h' IH).
- apply ccN_refl.
- apply ccN_sym. exact IH.
- exact (ccN_trans E m1 m2 m3 IH1 IH2).
- exact (ccN_bind E F m1 m2 f1 f2 IHm IHf).
- exact (ccN_lub E S1 S2 Hd1 Hd2 Rel IH H1 H2).
Qed.

(* hence the new congruence is sound and complete *)
Theorem ccN_iff_ev (m1 m2 : PR) :
ccN D m1 m2 <-> forall kappa, ev m1 kappa = ev m2 kappa.
Proof.
rewrite <- (ccO_iff_ev D ansA A2 GL2 GB2 tauE m1 m2).
split; [apply ccN_ccO | apply ccO_ccN].
Qed.

End WithTau.

(* without (C): the same rules, for no tau in particular *)
Inductive ccN5 : forall E : DCPO, TM E -> TM E -> Prop :=
| ccN5_eq1 : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT m) ->
    ccN5 D (ccT h) m
| ccN5_eq2 : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT (fbind m (thrk k))) ->
    ccN5 D (ccT h) m
| ccN5_nat : forall (h : CONT KD TT) (c : CONT D R),
    ccN5 D (fbind (ccT h) (thrk c)) (ccT (natB h c))
| ccN5_abort_bot : ccN5 D (abortK (@bot R)) (fbot ST D)
| ccN5_body : forall h h' : CONT KD TT,
    (forall k, ccN5 D (ofT (fonc h k)) (ofT (fonc h' k))) ->
    ccN5 D (ccT h) (ccT h')
| ccN5_refl : forall E m, ccN5 E m m
| ccN5_sym : forall E m1 m2, ccN5 E m1 m2 -> ccN5 E m2 m1
| ccN5_trans : forall E m1 m2 m3, ccN5 E m1 m2 -> ccN5 E m2 m3 -> ccN5 E m1 m3
| ccN5_bind : forall (E F : DCPO) (m1 m2 : TM E) (f1 f2 : CONT E (TM F)),
    ccN5 E m1 m2 -> (forall x, ccN5 F (fonc f1 x) (fonc f2 x)) ->
    ccN5 F (bind TM E F m1 f1) (bind TM E F m2 f2)
| ccN5_lub : forall (E : DCPO) (S1 S2 : Setof (TM E))
    (Hd1 : is_directed (P := TM E) S1) (Hd2 : is_directed (P := TM E) S2)
    (Rel : TM E -> TM E -> Prop),
    (forall m m', Rel m m' -> ccN5 E m m') ->
    (forall m1, member S1 m1 -> exists m2, member S2 m2 /\ Rel m1 m2) ->
    (forall m2, member S2 m2 -> exists m1, member S1 m1 /\ Rel m2 m1) ->
    ccN5 E (lub (d := TM E) S1 Hd1) (lub (d := TM E) S2 Hd2).

(* every rule of ccN5 is a rule of ccN, for every tau *)
Lemma ccN5_ccN (tauE : tauT) (E : DCPO) (m1 m2 : TM E) :
ccN5 E m1 m2 -> ccN tauE E m1 m2.
Proof.
intro H. induction H.
- now apply ccN_eq1.
- now apply ccN_eq2.
- apply ccN_nat.
- apply ccN_abort_bot.
- now apply ccN_body.
- apply ccN_refl.
- now apply ccN_sym.
- now apply (ccN_trans tauE E m1 m2 m3).
- now apply ccN_bind.
- now apply (ccN_lub tauE E S1 S2 Hd1 Hd2 Rel).
Qed.

(* hence (C) for tauE is not derivable without it when another tauE' differs on it *)
Theorem op_not_derivable (tauE tauE' : tauT) (a : A2) (u : LT (inr a))
(f : CONT (BT (inr a)) R) :
CallccKGen.tauAp D ansA A2 GL2 GB2 tauE' a u f <>
CallccKGen.tauAp D ansA A2 GL2 GB2 tauE a u f ->
~ ccN5 D (impureC ST D (inr a) u (ccomp abortKC f))
    (abortK (CallccKGen.tauAp D ansA A2 GL2 GB2 tauE a u f)).
Proof.
intros Hne H.
apply (ccN5_ccN tauE') in H.
pose proof (proj1 (ccN_iff_ev tauE' _ _) H (cstC D R (@bot R))) as E.
clear H. rename E into H.
rewrite (CallccKGen.ev_E_node D ansA A2 GL2 GB2 tauE'),
  (CallccKOps.evkE_abort D ansA A2 GL2 GB2 tauE') in H.
unfold CallccKGen.abortK in H.
rewrite (CallccKGen.ev_abort_node D ansA A2 GL2 GB2 tauE') in H.
exact (Hne H).
Qed.

End Ops.
