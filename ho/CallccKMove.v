(* Move does not follow from equations 1 and 2: a model with demonic choice. *)
From Stdlib Require Import FunctionalExtensionality PropExtensionality.
From Logic Require Import Truth.
From HO Require Import CallccKGen CallccKSem.
From HO Require CallccK.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.
Local Abbreviation B2 := HO.TreeLib.B2.

(* conjunction and disjunction of continuous truth values are continuous *)
Section TruthOps.

Variable X : DCPO.
Variables f g : X -> truth_CPO.
Hypothesis Hf : is_continuous (P1 := X) (P2 := truth_CPO) f.
Hypothesis Hg : is_continuous (P1 := X) (P2 := truth_CPO) g.

Lemma and_continuous : is_continuous (P1 := X) (P2 := truth_CPO) (fun x => f x /\ g x).
Proof.
assert (Hm : is_monotonic (P1 := X) (P2 := truth_CPO) (fun x => f x /\ g x)).
{ intros x y Hxy [H1 H2]. split.
  - exact (continuous_implies_monotonic _ Hf x y Hxy H1).
  - exact (continuous_implies_monotonic _ Hg x y Hxy H2). }
intros S Hd. exists (monotonic_directed S _ Hm Hd).
destruct (Hf S Hd) as (Hdf & Ef). destruct (Hg S Hd) as (Hdg & Eg).
apply propositional_extensionality. split.
- intros [H1 H2]. rewrite Ef in H1. rewrite Eg in H2. cbn in H1, H2 |- *.
  destruct H1 as (P1 & (x1 & Hx1 & ->) & H1).
  destruct H2 as (P2 & (x2 & Hx2 & ->) & H2).
  destruct (proj2 Hd x1 x2 Hx1 Hx2) as (z & Hz & Hz1 & Hz2).
  exists (f z /\ g z). split; [exists z; split; [exact Hz | reflexivity] | ].
  split.
  + exact (continuous_implies_monotonic _ Hf _ _ Hz1 H1).
  + exact (continuous_implies_monotonic _ Hg _ _ Hz2 H2).
- cbn. intros (P & (x & Hx & ->) & H1 & H2). split.
  + exact (continuous_implies_monotonic _ Hf _ _ (lub_is_upper S Hd x Hx) H1).
  + exact (continuous_implies_monotonic _ Hg _ _ (lub_is_upper S Hd x Hx) H2).
Qed.

Lemma or_continuous : is_continuous (P1 := X) (P2 := truth_CPO) (fun x => f x \/ g x).
Proof.
assert (Hm : is_monotonic (P1 := X) (P2 := truth_CPO) (fun x => f x \/ g x)).
{ intros x y Hxy [H1 | H2].
  - left. exact (continuous_implies_monotonic _ Hf x y Hxy H1).
  - right. exact (continuous_implies_monotonic _ Hg x y Hxy H2). }
intros S Hd. exists (monotonic_directed S _ Hm Hd).
destruct (Hf S Hd) as (Hdf & Ef). destruct (Hg S Hd) as (Hdg & Eg).
apply propositional_extensionality. split.
- intros [H1 | H2].
  + rewrite Ef in H1. cbn in H1 |- *.
    destruct H1 as (P1 & (x1 & Hx1 & ->) & H1).
    exists (f x1 \/ g x1). split; [exists x1; split; [exact Hx1 | reflexivity] | ].
    left. exact H1.
  + rewrite Eg in H2. cbn in H2 |- *.
    destruct H2 as (P2 & (x2 & Hx2 & ->) & H2).
    exists (f x2 \/ g x2). split; [exists x2; split; [exact Hx2 | reflexivity] | ].
    right. exact H2.
- cbn. intros (P & (x & Hx & ->) & [H1 | H2]).
  + left. exact (continuous_implies_monotonic _ Hf _ _ (lub_is_upper S Hd x Hx) H1).
  + right. exact (continuous_implies_monotonic _ Hg _ _ (lub_is_upper S Hd x Hx) H2).
Qed.

End TruthOps.

(* call/cc and one other operation, Choose, with truth values as results *)
Section Instance.

Local Abbreviation ansT := (const_padm truth_CPO).

(* Choose: no argument, a boolean response *)
Definition chGL (_ : unit) : ADM := const_adm U.
Definition chGB (_ : unit) : ADM := const_adm B2.

Local Abbreviation SA := (ccop + unit)%type.
Local Abbreviation GL := (GL12 ccop unit (ccGL U ansT) chGL).
Local Abbreviation GB := (GB12 ccop unit (ccGB U) chGB).
Local Abbreviation TP := (T12 ccop unit (ccGL U ansT) (ccGB U) chGL chGB U).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB U).
Local Abbreviation PR := (Compat.itree ST U).
Local Abbreviation toT := (gof_tree SA GL GB U).
Local Abbreviation ofT := (gas_tree SA GL GB U).
Local Abbreviation ofTC := (gunfoldTC SA GL GB U).
Local Abbreviation toTC := (gfoldTC SA GL GB U).
Local Abbreviation R := (pob ansT TP).
Local Abbreviation RVT := (RV U ansT unit chGL chGB).
Local Abbreviation KD := (CONT_DCPO U R).
Local Abbreviation HD := (CONT_DCPO KD TT).
Local Abbreviation CM := (cont_functor RVT U).
Local Abbreviation abortK := (CallccKGen.abortK U ansT unit chGL chGB).
Local Abbreviation abortKC := (CallccKGen.abortKC U ansT unit chGL chGB).
Local Abbreviation ccT := (CallccKGen.ccT U ansT unit chGL chGB).
Local Abbreviation ccC := (CallccKGen.ccC U ansT unit chGL chGB).

(* demonic choice: the result holds if it holds for both responses *)
Lemma chooseM_cont : is_continuous (P1 := CONT_DCPO B2 R) (P2 := R)
  (fun c : CONT B2 R => fonc c true /\ fonc c false).
Proof.
apply (and_continuous (CONT_DCPO B2 R)).
- exact (eval_at_continuous B2 R true).
- exact (eval_at_continuous B2 R false).
Qed.

Definition chooseM : CONT (CONT_DCPO B2 R) R :=
@Build_CONT (CONT_DCPO B2 R) R (fun c : CONT B2 R => fonc c true /\ fonc c false)
  chooseM_cont.

Definition tauC : tauTS U ansT unit chGL chGB :=
fun _ => cstC U (CONT_DCPO (CONT_DCPO B2 R) R) chooseM.

(* the continuation whose result is always False *)
Local Abbreviation botk := (cont_bot U R).

(* the model's call/cc: F k k /\ (F k botk \/ F botk k) *)
Lemma scc_cont (F : CONT KD CM) :
is_continuous (P1 := KD) (P2 := R)
  (fun k : CONT U R => fonc (fonc F k : CONT KD R) k /\
     (fonc (fonc F k : CONT KD R) botk \/ fonc (fonc F botk : CONT KD R) k)).
Proof.
apply (and_continuous KD).
- exact (comp_is_continuous (P1 := KD) (P2 := PROD_DCPO (CONT_DCPO KD R) KD) (P3 := R)
    Cont.eval (fun k => (fonc F k : CONT KD R, k))
    (Cont.eval_is_continuous (A := KD) (B := R))
    (pairing_is_continuous KD (CONT_DCPO KD R) KD _ _ (cont F)
       (id_is_continuous (P := KD)))).
- apply (or_continuous KD).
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
apply (and_continuous (CONT_DCPO KD CM)).
- exact (comp_is_continuous (P1 := CONT_DCPO KD CM) (P2 := CONT_DCPO KD R) (P3 := R)
    (fun y : CONT KD R => fonc y k) (fun F : CONT KD CM => fonc F k)
    (eval_at_continuous KD R k) (eval_at_continuous KD CM k)).
- apply (or_continuous (CONT_DCPO KD CM)).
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

(* the trees *)
Definition chooseT : Compat.itree ST B2 := trig ST (inr tt) tt.

(* for the result b of Choose: abort to k at tt if b, else return tt *)
Definition hb (b : bool) (k : CONT U R) : TT :=
toT (if b then abortK (fonc k tt) else pure ST U tt).

Lemma hb_cont (b : bool) : is_continuous (P1 := KD) (P2 := TT) (hb b).
Proof.
destruct b; unfold hb.
- exact (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := TT) toT
    (fun k : CONT U R => abortK (fonc k tt)) (cont toTC)
    (comp_is_continuous (P1 := KD) (P2 := R) (P3 := PR) abortK
       (fun k : CONT U R => fonc k tt) (cont abortKC) (eval_at_continuous U R tt))).
- exact (cst_is_continuous (P1 := KD) (P2 := TT) _).
Qed.

Definition hB : CONT B2 HD :=
@Build_CONT B2 HD (fun b => @Build_CONT KD TT (hb b) (hb_cont b))
  (from_discrete_cont _).

(* evaluation of a body at k *)
Definition atk (k : CONT U R) : CONT HD TT :=
@Build_CONT HD TT (fun h => fonc h k) (eval_at_continuous KD TT k).

Lemma hL_cont :
is_continuous (P1 := KD) (P2 := TT)
  (fun k => toT (fbind chooseT (ccomp ofTC (ccomp (atk k) hB)))).
Proof.
apply (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := TT) toT _ (cont toTC)).
apply (comp_is_continuous (P1 := KD) (P2 := CONT_DCPO B2 PR) (P3 := PR)
  (fun g => fbind chooseT g) (fun k => ccomp ofTC (ccomp (atk k) hB))
  (@fbind_is_continuous_snd ST B2 U chooseT)).
apply (into_cont KD B2 PR). intro b.
exact (comp_is_continuous (P1 := KD) (P2 := TT) (P3 := PR) ofT
  (fun k => fonc (fonc hB b) k) (cont ofTC) (cont (fonc hB b))).
Qed.

Definition hL : HD := @Build_CONT KD TT _ hL_cont.

(* an instance of move: Choose at the start of the body moves out of call/cc *)
Definition lhs : PR := ccT hL.
Definition rhs : PR := fbind chooseT (ccomp ccC hB).

(* in the standard semantics, the two sides are equal *)
Local Abbreviation ev := (CallccKGen.ev U ansT unit chGL chGB tauC).
Local Abbreviation evT := (CallccKGen.evT U ansT unit chGL chGB tauC).

Lemma ev_choose (g : CONT B2 PR) (kappa : CONT U R) :
ev (fbind chooseT g) kappa = (ev (fonc g true) kappa /\ ev (fonc g false) kappa).
Proof.
transitivity (ev (impureC ST U (inr tt) tt g) kappa).
- f_equal. symmetry.
  exact (CallccKGen.impureC_trig U ansT unit chGL chGB U (inr tt) tt g).
- rewrite (CallccKGen.ev_E_node U ansT unit chGL chGB tauC tt tt g kappa). reflexivity.
Qed.

Lemma ev_hb (b : bool) (kappa : CONT U R) : evT (hb b kappa) kappa = fonc kappa tt.
Proof.
destruct b; unfold hb.
- exact (CallccKGen.ev_abort_node U ansT unit chGL chGB tauC _ _ kappa).
- exact (CallccKGen.ev_pure U ansT unit chGL chGB tauC tt kappa).
Qed.

Lemma ev_ccT (h : HD) (kappa : CONT U R) : ev (ccT h) kappa = evT (fonc h kappa) kappa.
Proof.
rewrite (CallccKGen.ccT_callccK U ansT unit chGL chGB),
  (CallccKGen.ev_callcc U ansT unit chGL chGB tauC),
  (CallccKGen.evk_ret U ansT unit chGL chGB tauC).
reflexivity.
Qed.

Theorem move_true (kappa : CONT U R) : ev lhs kappa = ev rhs kappa.
Proof.
unfold lhs, rhs. rewrite ev_ccT, ev_choose.
change (ev (fbind chooseT (ccomp ofTC (ccomp (atk kappa) hB))) kappa =
  (ev (ccT (fonc hB true)) kappa /\ ev (ccT (fonc hB false)) kappa)).
rewrite ev_choose, !ev_ccT.
change ((evT (toT (ofT (hb true kappa))) kappa /\ evT (toT (ofT (hb false kappa))) kappa) =
  (evT (hb true kappa) kappa /\ evT (hb false kappa) kappa)).
rewrite !gof_as_tree. reflexivity.
Qed.

(* in the model, they differ *)
Local Abbreviation evS := (ev_S U ansT unit chGL chGB tauC SCm).
Local Abbreviation evTS := (evT_S U ansT unit chGL chGB tauC SCm).

Lemma evS_choose (g : CONT B2 PR) (kappa : CONT U R) :
evS (fbind chooseT g) kappa = (evS (fonc g true) kappa /\ evS (fonc g false) kappa).
Proof.
transitivity (evS (impureC ST U (inr tt) tt g) kappa).
- f_equal. symmetry.
  exact (CallccKGen.impureC_trig U ansT unit chGL chGB U (inr tt) tt g).
- rewrite (ev_S_E_node U ansT unit chGL chGB tauC SCm tt tt g kappa). reflexivity.
Qed.

Lemma evS_hb (b : bool) (c q : CONT U R) :
evTS (hb b c) q = (if b then fonc c tt else fonc q tt).
Proof.
destruct b; unfold hb.
- exact (ev_S_abort U ansT unit chGL chGB tauC SCm _ q).
- exact (ev_S_pure U ansT unit chGL chGB tauC SCm tt q).
Qed.

Lemma evS_ccT (h : HD) (kappa : CONT U R) :
evS (ccT h) kappa =
(evTS (fonc h kappa) kappa /\
 (evTS (fonc h kappa) botk \/ evTS (fonc h botk) kappa)).
Proof.
rewrite (CallccKGen.ccT_callccK U ansT unit chGL chGB),
  (ev_S_callcc U ansT unit chGL chGB tauC SCm),
  (kont_S_ret U ansT unit chGL chGB tauC SCm).
reflexivity.
Qed.

Lemma evS_hL (c q : CONT U R) : evTS (fonc hL c) q = (fonc c tt /\ fonc q tt).
Proof.
change (evS (fbind chooseT (ccomp ofTC (ccomp (atk c) hB))) q = (fonc c tt /\ fonc q tt)).
rewrite evS_choose.
change ((evTS (toT (ofT (hb true c))) q /\ evTS (toT (ofT (hb false c))) q) =
  (fonc c tt /\ fonc q tt)).
rewrite !gof_as_tree.
rewrite !evS_hb. reflexivity.
Qed.

(* the continuation whose result is always True *)
Definition kap0 : CONT U R := cstC U R True.

Lemma evS_lhs_false : ~ evS lhs kap0.
Proof.
unfold lhs. rewrite evS_ccT, !evS_hL. cbn. tauto.
Qed.

Lemma evS_rhs_true : evS rhs kap0.
Proof.
unfold rhs. rewrite evS_choose.
change (evS (ccT (fonc hB true)) kap0 /\ evS (ccT (fonc hB false)) kap0).
rewrite !evS_ccT.
change ((evTS (hb true kap0) kap0 /\
   (evTS (hb true kap0) botk \/ evTS (hb true botk) kap0)) /\
  (evTS (hb false kap0) kap0 /\
   (evTS (hb false kap0) botk \/ evTS (hb false botk) kap0))).
rewrite !evS_hb. cbn. tauto.
Qed.

(* hence the two sides are not congruent: move does not follow from equations 1 and 2 *)
Theorem move_not_derivable : ~ cc_cong U ansT unit chGL chGB U lhs rhs.
Proof.
intro H.
pose proof (cc_cong_S_ev U ansT unit chGL chGB tauC SCm SCm_law1 SCm_law2
  lhs rhs kap0 H) as E.
apply evS_lhs_false. rewrite E. exact evS_rhs_true.
Qed.

(* the model's call/cc is not call/cc, yet it satisfies equations 1 and 2 *)
Corollary SCm_not_callcc :
exists F : CONT KD CM, fonc SCm F <> CallccK.cont_callcck U RVT F.
Proof.
set (F := ccomp (evC_S U ansT unit chGL chGB tauC SCm) hL).
exists F. intro E.
assert (HF : forall c q : CONT U R,
  fonc (fonc F c : CONT KD R) q = (fonc c tt /\ fonc q tt))
  by (intros c q; exact (evS_hL c q)).
assert (E1 := f_equal (fun m : CM => fonc (m : CONT KD R) kap0) E). cbn beta in E1.
change ((fonc (fonc F kap0 : CONT KD R) kap0 /\
  (fonc (fonc F kap0 : CONT KD R) botk \/ fonc (fonc F botk : CONT KD R) kap0)) =
  fonc (fonc F kap0 : CONT KD R) kap0) in E1.
rewrite !HF in E1. cbn in E1.
assert (H : True /\ True) by tauto. rewrite <- E1 in H. tauto.
Qed.

End Instance.
