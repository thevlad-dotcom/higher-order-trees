(* Equations 1 and 2 do not derive the nested collapse: the model of CallccKMove. *)
From Stdlib Require Import FunctionalExtensionality PropExtensionality.
From Logic Require Import Truth.
From HO Require Import CallccKGen CallccKSem.
From HO Require CallccK CallccKMove.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* call/cc and any other operations, with truth values as results *)
Section Nested.

Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

Local Abbreviation ansT := (const_padm truth_CPO).
Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL U ansT) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB U) GB2).
Local Abbreviation TP := (T12 ccop A2 (ccGL U ansT) (ccGB U) GL2 GB2 U).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB U).
Local Abbreviation PR := (Compat.itree ST U).
Local Abbreviation toT := (gof_tree SA GL GB U).
Local Abbreviation toTC := (gfoldTC SA GL GB U).
Local Abbreviation R := (pob ansT TP).
Local Abbreviation RVT := (RV U ansT A2 GL2 GB2).
Local Abbreviation KD := (CONT_DCPO U R).
Local Abbreviation HD := (CONT_DCPO KD TT).
Local Abbreviation CM := (cont_functor RVT U).
Local Abbreviation abortK := (CallccKGen.abortK U ansT A2 GL2 GB2).
Local Abbreviation abortKC := (CallccKGen.abortKC U ansT A2 GL2 GB2).
Local Abbreviation ccT := (CallccKGen.ccT U ansT A2 GL2 GB2).
Local Abbreviation ccC := (CallccKGen.ccC U ansT A2 GL2 GB2).

Variable tauE : tauTS U ansT A2 GL2 GB2.

(* the continuation whose result is always False *)
Local Abbreviation botk := (cont_bot U R).

(* the model's call/cc: F k k /\ (F k botk \/ F botk k) *)
Lemma scc_cont (F : CONT KD CM) :
is_continuous (P1 := KD) (P2 := R)
  (fun k : CONT U R => fonc (fonc F k : CONT KD R) k /\
     (fonc (fonc F k : CONT KD R) botk \/ fonc (fonc F botk : CONT KD R) k)).
Proof.
apply (CallccKMove.and_continuous KD).
- exact (comp_is_continuous (P1 := KD) (P2 := PROD_DCPO (CONT_DCPO KD R) KD) (P3 := R)
    Cont.eval (fun k => (fonc F k : CONT KD R, k))
    (Cont.eval_is_continuous (A := KD) (B := R))
    (pairing_is_continuous KD (CONT_DCPO KD R) KD _ _ (cont F)
       (id_is_continuous (P := KD)))).
- apply (CallccKMove.or_continuous KD).
  + exact (comp_is_continuous (P1 := KD) (P2 := CONT_DCPO KD R) (P3 := R)
      (fun y : CONT KD R => fonc y botk) (fonc F) (eval_at_continuous KD R botk)
      (cont F)).
  + exact (cont (fonc F botk : CONT KD R)).
Qed.

Definition scc1 (F : CONT KD CM) : CM :=
@Build_CONT KD R
  (fun k : CONT U R => fonc (fonc F k : CONT KD R) k /\
     (fonc (fonc F k : CONT KD R) botk \/ fonc (fonc F botk : CONT KD R) k))
  (scc_cont F).

Lemma scc1_continuous : is_continuous (P1 := CONT_DCPO KD CM) (P2 := CM) scc1.
Proof.
apply (into_cont (CONT_DCPO KD CM) KD R). intro k.
apply (CallccKMove.and_continuous (CONT_DCPO KD CM)).
- exact (comp_is_continuous (P1 := CONT_DCPO KD CM) (P2 := CONT_DCPO KD R) (P3 := R)
    (fun y : CONT KD R => fonc y k) (fun F : CONT KD CM => fonc F k)
    (eval_at_continuous KD R k) (eval_at_continuous KD CM k)).
- apply (CallccKMove.or_continuous (CONT_DCPO KD CM)).
  + exact (comp_is_continuous (P1 := CONT_DCPO KD CM) (P2 := CONT_DCPO KD R) (P3 := R)
      (fun y : CONT KD R => fonc y botk) (fun F : CONT KD CM => fonc F k)
      (eval_at_continuous KD R botk) (eval_at_continuous KD CM k)).
  + exact (comp_is_continuous (P1 := CONT_DCPO KD CM) (P2 := CONT_DCPO KD R) (P3 := R)
      (fun y : CONT KD R => fonc y k) (fun F : CONT KD CM => fonc F botk)
      (eval_at_continuous KD R k) (eval_at_continuous KD CM botk)).
Qed.

Definition SCm : CONT (CONT_DCPO KD CM) CM :=
@Build_CONT (CONT_DCPO KD CM) CM scc1 scc1_continuous.

(* the model's call/cc satisfies the two equations *)
Lemma SCm_law1 (m : CM) :
fonc SCm (Build_CONT KD CM (fun _ => m) (cst_is_continuous m)) = m.
Proof.
apply CONT_equal. extensionality k. cbn.
apply propositional_extensionality. tauto.
Qed.

Lemma SCm_law2 (m : CM) :
fonc SCm (CallccK.esc_bodyk U RVT m) = m.
Proof.
apply CONT_equal. extensionality k.
assert (E : forall c q : CONT U R,
  fonc (fonc (CallccK.esc_bodyk U RVT m) c : CONT KD R) q = fonc m c).
{ intros c q. cbn. f_equal. apply CONT_equal. reflexivity. }
change ((fonc (fonc (CallccK.esc_bodyk U RVT m) k : CONT KD R) k /\
  (fonc (fonc (CallccK.esc_bodyk U RVT m) k : CONT KD R) botk \/
   fonc (fonc (CallccK.esc_bodyk U RVT m) botk : CONT KD R) k)) = fonc m k).
rewrite !E. apply propositional_extensionality. tauto.
Qed.

(* B k k' = abort (k tt /\ k' tt) *)
Definition thrA (k k' : CONT U R) : TT := toT (abortK (fonc k tt /\ fonc k' tt)).

Lemma and_tt_cont (f : KD -> CONT U R) (g : KD -> CONT U R) :
is_continuous (P1 := KD) (P2 := KD) f -> is_continuous (P1 := KD) (P2 := KD) g ->
is_continuous (P1 := KD) (P2 := TT)
  (fun k => toT (abortK (fonc (f k) tt /\ fonc (g k) tt))).
Proof.
intros Hf Hg.
exact (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := TT) toT
  (fun k => abortK (fonc (f k) tt /\ fonc (g k) tt)) (cont toTC)
  (comp_is_continuous (P1 := KD) (P2 := R) (P3 := PR) abortK
     (fun k => fonc (f k) tt /\ fonc (g k) tt) (cont abortKC)
     (CallccKMove.and_continuous KD (fun k => fonc (f k) tt) (fun k => fonc (g k) tt)
        (comp_is_continuous (P1 := KD) (P2 := KD) (P3 := R)
           (fun k => fonc k tt) f (eval_at_continuous U R tt) Hf)
        (comp_is_continuous (P1 := KD) (P2 := KD) (P3 := R)
           (fun k => fonc k tt) g (eval_at_continuous U R tt) Hg)))).
Qed.

Definition hI (k : CONT U R) : HD :=
@Build_CONT KD TT (thrA k)
  (and_tt_cont (fun _ => k) (fun k' => k')
     (cst_is_continuous (P1 := KD) (P2 := KD) k) (id_is_continuous (P := KD))).

Lemma hI_cont : is_continuous (P1 := KD) (P2 := HD) hI.
Proof.
apply (into_cont KD KD TT). intro k'.
exact (and_tt_cont (fun k => k) (fun _ => k')
  (id_is_continuous (P := KD)) (cst_is_continuous (P1 := KD) (P2 := KD) k')).
Qed.

(* the outer body: k |-> callcc (k' |-> B k k') *)
Lemma hN_cont : is_continuous (P1 := KD) (P2 := TT) (fun k => toT (ccT (hI k))).
Proof.
exact (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := TT) toT
  (fun k => ccT (hI k)) (cont toTC)
  (comp_is_continuous (P1 := KD) (P2 := HD) (P3 := PR) ccT hI (cont ccC) hI_cont)).
Qed.

Definition hN : HD := @Build_CONT KD TT (fun k => toT (ccT (hI k))) hN_cont.

(* the collapsed body: k |-> B k k *)
Definition hD : HD :=
@Build_CONT KD TT (fun k => thrA k k)
  (and_tt_cont (fun k => k) (fun k => k)
     (id_is_continuous (P := KD)) (id_is_continuous (P := KD))).

(* an instance of the nested collapse *)
Definition lhsN : PR := ccT hN.
Definition rhsN : PR := ccT hD.

(* in the standard semantics, the two sides are equal *)
Local Abbreviation ev := (CallccKGen.ev U ansT A2 GL2 GB2 tauE).
Local Abbreviation evT := (CallccKGen.evT U ansT A2 GL2 GB2 tauE).

Lemma ev_ccT (h : HD) (kappa : CONT U R) : ev (ccT h) kappa = evT (fonc h kappa) kappa.
Proof.
rewrite (CallccKGen.ccT_callccK U ansT A2 GL2 GB2),
  (CallccKGen.ev_callcc U ansT A2 GL2 GB2 tauE),
  (CallccKGen.evk_ret U ansT A2 GL2 GB2 tauE).
reflexivity.
Qed.

Theorem nested_true (kappa : CONT U R) : ev lhsN kappa = ev rhsN kappa.
Proof.
unfold lhsN, rhsN. rewrite !ev_ccT.
change (ev (ccT (hI kappa)) kappa = evT (thrA kappa kappa) kappa).
rewrite ev_ccT. reflexivity.
Qed.

(* in the model, they differ *)
Local Abbreviation evS := (ev_S U ansT A2 GL2 GB2 tauE SCm).
Local Abbreviation evTS := (evT_S U ansT A2 GL2 GB2 tauE SCm).

Lemma evS_ccT (h : HD) (kappa : CONT U R) :
evS (ccT h) kappa =
(evTS (fonc h kappa) kappa /\
 (evTS (fonc h kappa) botk \/ evTS (fonc h botk) kappa)).
Proof.
rewrite (CallccKGen.ccT_callccK U ansT A2 GL2 GB2),
  (ev_S_callcc U ansT A2 GL2 GB2 tauE SCm),
  (kont_S_ret U ansT A2 GL2 GB2 tauE SCm).
reflexivity.
Qed.

Lemma evS_thrA (c c' q : CONT U R) : evTS (thrA c c') q = (fonc c tt /\ fonc c' tt).
Proof.
exact (ev_S_abort U ansT A2 GL2 GB2 tauE SCm _ q).
Qed.

Lemma evS_hN (c q : CONT U R) :
evTS (fonc hN c) q =
((fonc c tt /\ fonc q tt) /\
 ((fonc c tt /\ fonc q tt) \/ (fonc c tt /\ fonc botk tt))).
Proof.
change (evS (ccT (hI c)) q =
  ((fonc c tt /\ fonc q tt) /\
   ((fonc c tt /\ fonc q tt) \/ (fonc c tt /\ fonc botk tt)))).
rewrite evS_ccT.
change ((evTS (thrA c q) q /\ (evTS (thrA c q) botk \/ evTS (thrA c botk) q)) =
  ((fonc c tt /\ fonc q tt) /\
   ((fonc c tt /\ fonc q tt) \/ (fonc c tt /\ fonc botk tt)))).
rewrite !evS_thrA. reflexivity.
Qed.

(* the continuation whose result is always True *)
Definition kap0 : CONT U R := cstC U R True.

Lemma evS_lhsN_false : ~ evS lhsN kap0.
Proof.
unfold lhsN. rewrite evS_ccT, !evS_hN. cbn. tauto.
Qed.

Lemma evS_rhsN_true : evS rhsN kap0.
Proof.
unfold rhsN. rewrite evS_ccT.
change (evTS (thrA kap0 kap0) kap0 /\
  (evTS (thrA kap0 kap0) botk \/ evTS (thrA botk botk) kap0)).
rewrite !evS_thrA. cbn. tauto.
Qed.

(* hence equations 1 and 2 do not derive the nested collapse *)
Theorem nested_not_derivable :
(forall kappa, ev lhsN kappa = ev rhsN kappa) /\
~ cc_cong U ansT A2 GL2 GB2 U lhsN rhsN.
Proof.
split; [exact nested_true | ].
intro H.
pose proof (cc_cong_S_ev U ansT A2 GL2 GB2 tauE SCm SCm_law1 SCm_law2
  lhsN rhsN kap0 H) as E.
apply evS_lhsN_false. rewrite E. exact evS_rhsN_true.
Qed.

End Nested.
