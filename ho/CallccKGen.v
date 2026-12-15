From Stdlib Require Import FunctionalExtensionality.
From HO Require Export HOCommon DomEqSum.
From Logic Require Export Continuation.
From HO Require CallccK.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* a function into continuous functions is continuous if it is so pointwise *)
Lemma into_cont (P A B : DCPO) (f : P -> CONT A B) :
(forall a, is_continuous (P1 := P) (P2 := B) (fun p => fonc (f p) a)) ->
is_continuous (P1 := P) (P2 := CONT_DCPO A B) f.
Proof.
intro H.
apply (fonc_enough_for_cont (A := P) (B := A) (C := B)).
apply (exp_is_continuous (P := P) (A := A) (B := B)).
exact H.
Qed.

Lemma admissible_and (X : DCPO) (P Q : X -> Prop) :
admissible P -> admissible Q -> admissible (fun x => P x /\ Q x).
Proof.
intros HP HQ S Hd H. split.
- apply HP. intros x Hx. exact (proj1 (H x Hx)).
- apply HQ. intros x Hx. exact (proj2 (H x Hx)).
Qed.

(* the empty domain *)
Definition EmptyB : DCPO := discrete_DCPO Empty_set.

(* a fixed domain with a least element *)
Definition const_padm (C : CPO) : PADM :=
{| pa := const_adm C; pab := fun _ => @bot C;
   pab_least := fun _ => @bot_least C |}.

(* call/cc: capture the continuation; abort: result at once *)
Inductive ccop : Type := Callcc | Abort.

(* call/cc with the operations of another signature *)
Section CallccKGen.

(* the values returned by programs *)
Variable D : DCPO.

(* the results, a pointed domain construction *)
Variable ansA : PADM.

(* the other operations: a signature over a parameter *)
Variable A2 : Type.
Variables GL2 GB2 : A2 -> ADM.

(* continuations: from values to results *)
Definition kA : PADM := fun_padm (const_adm D) ansA.

(* Callcc takes a function from continuations to programs *)
Definition ccGL (a : ccop) : ADM :=
match a with
| Callcc => fun_adm kA par_padm
| Abort => pa ansA
end.

(* Abort has no response *)
Definition ccGB (a : ccop) : ADM :=
match a with
| Callcc => const_adm D
| Abort => const_adm EmptyB
end.

(* the sum of the two signatures, and its solution *)
Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 ccGL GL2).
Local Abbreviation GB := (GB12 ccop A2 ccGB GB2).
Local Abbreviation TP := (T12 ccop A2 ccGL ccGB GL2 GB2 D).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB D).
Local Abbreviation PR := (Compat.itree ST D).
Local Abbreviation LT := (GSL SA GL TP).
Local Abbreviation BT := (GSB SA GB TP).
Local Abbreviation LabS := (Lab SA LT D).
Local Abbreviation PosS := (Pos SA BT).
Local Abbreviation pos := (sg SA (fun a => BT a)).
Local Abbreviation RTS := (Root SA LT BT D).
Local Abbreviation KDS := (Kid SA LT BT D).
Local Abbreviation toT := (gof_tree SA GL GB D).
Local Abbreviation ofT := (gas_tree SA GL GB D).
Local Abbreviation toTC := (gfoldTC SA GL GB D).
Local Abbreviation ofTC := (gunfoldTC SA GL GB D).

(* results, continuations, arguments of Callcc *)
Local Abbreviation R := (pob ansA TP).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation HD := (CONT_DCPO KD TT).
Local Abbreviation Y := (CONT_DCPO KD R).
Local Abbreviation EV := (CONT_DCPO TT Y).

(* the results, as observations of the continuation monad *)
Definition RV : CPO := R.

(* the continuation monad over the results *)
Definition NR : MONAD := (N RV).

(* the interpretation of the other operations *)
Variable tauE : forall a : A2, CONT (LT (inr a)) (NR (BT (inr a))).

(* programs *)
Definition emptyK : CONT EmptyB PR :=
@Build_CONT EmptyB PR (fun e : Empty_set => match e with end)
  (@from_discrete_cont Empty_set PR _).

Definition callccK (h : CONT KD TT) (k : CONT D PR) : PR :=
impureC ST D (inl Callcc) h k.
Definition abortK (o : R) : PR := impureC ST D (inl Abort) o emptyK.

Lemma rootS (a : SA) (u : sL ST a) (k : CONT (sB ST a) PR) :
RTS (impureC ST D a u k) = lift (lop SA LT D a u).
Proof.
exact (Root_NodeC _ _ _ _ _ _).
Qed.

Lemma rootP (x : D) : RTS (pure ST D x) = lift (lret SA LT D x).
Proof.
exact (Root_NodeC _ _ _ _ _ _).
Qed.

Lemma rootS_bot : RTS (fbot ST D) = lbot.
Proof.
exact (Root_fbot ST D).
Qed.

Lemma kidS (a : SA) (u : sL ST a) (k : CONT (sB ST a) PR) (b : sB ST a) :
KDS (impureC ST D a u k) (pos a b) = fonc k b.
Proof.
exact (Kid_impureC ST D a u k b).
Qed.

(* the program that results o, whatever its continuation *)
Definition thr (o : R) : TT := toT (abortK o).

Lemma thr_continuous : is_continuous (P1 := R) (P2 := TT) thr.
Proof.
exact (comp_is_continuous (P1 := R) (P2 := PR) (P3 := TT) toT abortK
  (cont toTC) (impureC_continuous_u ST D (inl Abort) emptyK)).
Qed.

Definition thrC : CONT R TT := @Build_CONT R TT thr thr_continuous.

Definition atK (kappa : CONT D R) : CONT Y R :=
@Build_CONT Y R (fun y : CONT KD R => fonc y kappa)
  (eval_at_continuous KD R kappa).

(* the continuation d |-> r (k d) kappa *)
Definition kont (r : CONT TT Y) (k : CONT D PR) (kappa : CONT D R) :
CONT D R :=
ccomp (atK kappa) (ccomp r (ccomp toTC k)).

(* the body h on the continuation c, run with c *)
Definition core (r : CONT TT Y) (h : CONT KD TT) (c : CONT D R) : R :=
fonc (fonc r (fonc h c)) c.

Lemma at2_cont (t : TT) (kappa : CONT D R) :
is_continuous (P1 := EV) (P2 := R)
  (fun r : CONT TT Y => fonc (fonc r t) kappa).
Proof.
exact (comp_is_continuous (P1 := EV) (P2 := Y) (P3 := R)
  (fun y : CONT KD R => fonc y kappa) (fun r : CONT TT Y => fonc r t)
  (eval_at_continuous KD R kappa) (eval_at_continuous TT Y t)).
Qed.

Lemma kont_cont_r (k : CONT D PR) (kappa : CONT D R) :
is_continuous (P1 := EV) (P2 := KD) (fun r => kont r k kappa).
Proof.
apply (into_cont EV D R). intro d.
exact (at2_cont (toT (fonc k d)) kappa).
Qed.

Lemma kont_cont_k (r : CONT TT Y) (kappa : CONT D R) :
is_continuous (P1 := CONT_DCPO D PR) (P2 := KD) (fun k => kont r k kappa).
Proof.
apply (into_cont (CONT_DCPO D PR) D R). intro d.
exact (comp_is_continuous (P1 := CONT_DCPO D PR) (P2 := Y) (P3 := R)
  (fonc (atK kappa)) (fun k : CONT D PR => fonc r (toT (fonc k d)))
  (cont (atK kappa))
  (comp_is_continuous (P1 := CONT_DCPO D PR) (P2 := TT) (P3 := Y)
     (fonc r) (fun k : CONT D PR => toT (fonc k d)) (cont r)
     (comp_is_continuous (P1 := CONT_DCPO D PR) (P2 := PR) (P3 := TT)
        toT (fun k : CONT D PR => fonc k d) (cont toTC)
        (eval_at_continuous D PR d)))).
Qed.

Lemma kont_cont_kappa (r : CONT TT Y) (k : CONT D PR) :
is_continuous (P1 := KD) (P2 := KD) (kont r k).
Proof.
apply (into_cont KD D R). intro d.
exact (cont (fonc r (toT (fonc k d)))).
Qed.

Lemma core_cont_h (r : CONT TT Y) (c : CONT D R) :
is_continuous (P1 := HD) (P2 := R) (fun h => core r h c).
Proof.
exact (comp_is_continuous (P1 := HD) (P2 := Y) (P3 := R)
  (fonc (atK c)) (fun h : CONT KD TT => fonc r (fonc h c))
  (cont (atK c))
  (comp_is_continuous (P1 := HD) (P2 := TT) (P3 := Y)
     (fonc r) (fun h : CONT KD TT => fonc h c) (cont r)
     (eval_at_continuous KD TT c))).
Qed.

Lemma core_gen (P : DCPO) (h : CONT KD TT) (rr : P -> CONT TT Y)
(c : P -> CONT D R) :
is_continuous (P1 := P) (P2 := EV) rr ->
is_continuous (P1 := P) (P2 := KD) c ->
is_continuous (P1 := P) (P2 := R) (fun p => core (rr p) h (c p)).
Proof.
intros Hr Hc.
apply (comp_is_continuous (P1 := P) (P2 := PROD_DCPO Y KD) (P3 := R)
  eval (fun p => (fonc (rr p) (fonc h (c p)), c p))
  (eval_is_continuous (A := KD) (B := R))).
apply (pairing_is_continuous P Y KD); [ | exact Hc].
apply (comp_is_continuous (P1 := P) (P2 := PROD_DCPO EV TT) (P3 := Y)
  eval (fun p => (rr p, fonc h (c p)))
  (eval_is_continuous (A := TT) (B := Y))).
apply (pairing_is_continuous P EV TT); [exact Hr | ].
exact (comp_is_continuous (P1 := P) (P2 := KD) (P3 := TT)
  (fonc h) c (cont h) Hc).
Qed.

(* the subtrees of a tree, as a continuous function of the tree *)
Definition kidK (m : PR) : CONT PosS PR :=
@Build_CONT PosS PR (KDS m)
  (Kid_continuous SA LT BT D m).

Lemma kidK_continuous : is_continuous (P1 := PR) (P2 := CONT_DCPO PosS PR) kidK.
Proof.
apply (into_cont PR PosS PR). intro x.
exact (Kid_continuous_tree SA LT BT D x).
Qed.

Definition posC : CONT D PosS :=
@Build_CONT D PosS (pos (inl Callcc)) (sg_continuous SA (fun a => BT a) (inl Callcc)).

Definition kd (K : CONT PosS PR) : CONT D PR := ccomp K posC.

Lemma kd_continuous :
is_continuous (P1 := CONT_DCPO PosS PR) (P2 := CONT_DCPO D PR) kd.
Proof.
apply (into_cont (CONT_DCPO PosS PR) D PR). intro d.
exact (eval_at_continuous PosS PR (pos (inl Callcc) d)).
Qed.

(* the result of the subtree at a response, as a function of the subtrees *)
Lemma subK_cont (r : CONT TT Y) (kappa : CONT D R) (x : PosS) :
is_continuous (P1 := CONT_DCPO PosS PR) (P2 := R)
  (fun K : CONT PosS PR => fonc (fonc r (toT (fonc K x))) kappa).
Proof.
exact (comp_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := Y) (P3 := R)
  (fonc (atK kappa)) (fun K : CONT PosS PR => fonc r (toT (fonc K x)))
  (cont (atK kappa))
  (comp_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := TT) (P3 := Y)
     (fonc r) (fun K : CONT PosS PR => toT (fonc K x)) (cont r)
     (comp_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := PR) (P3 := TT)
        toT (fun K : CONT PosS PR => fonc K x) (cont toTC)
        (eval_at_continuous PosS PR x)))).
Qed.

(* an operation of the other signature, on a continuation of its responses *)
Definition tauAp (a : A2) (u : LT (inr a)) (c : CONT (BT (inr a)) R) : R :=
fonc (fonc (tauE a) u : CONT (CONT_DCPO (BT (inr a)) R) R) c.

Lemma tauAp_cont_c (a : A2) (u : LT (inr a)) :
is_continuous (P1 := CONT_DCPO (BT (inr a)) R) (P2 := R) (tauAp a u).
Proof.
exact (cont (fonc (tauE a) u : CONT (CONT_DCPO (BT (inr a)) R) R)).
Qed.

Lemma tauAp_cont_u (a : A2) (c : CONT (BT (inr a)) R) :
is_continuous (P1 := LT (inr a)) (P2 := R) (fun u => tauAp a u c).
Proof.
exact (comp_is_continuous (P1 := LT (inr a))
  (P2 := CONT_DCPO (CONT_DCPO (BT (inr a)) R) R) (P3 := R)
  (fun y : CONT (CONT_DCPO (BT (inr a)) R) R => fonc y c)
  (fonc (tauE a))
  (eval_at_continuous (CONT_DCPO (BT (inr a)) R) R c) (cont (tauE a))).
Qed.

Lemma tauAp_mono (a : A2) (u : LT (inr a)) (c c' : CONT (BT (inr a)) R) :
(forall b, ord (p := R) (fonc c b) (fonc c' b)) ->
ord (p := R) (tauAp a u c) (tauAp a u c').
Proof.
intro H.
apply (continuous_implies_monotonic _ (tauAp_cont_c a u)).
exact H.
Qed.

(* the continuation b |-> r (k b) kappa, on the responses of a *)
Definition kontE (r : CONT TT Y) (a : A2) (k : CONT (BT (inr a)) PR)
(kappa : CONT D R) : CONT (BT (inr a)) R :=
ccomp (atK kappa) (ccomp r (ccomp toTC k)).

Definition posE (a : A2) : CONT (BT (inr a)) PosS :=
@Build_CONT (BT (inr a)) PosS (pos (inr a))
  (sg_continuous SA (fun a => BT a) (inr a)).

(* the results of the subtrees at the responses of a *)
Definition subk (r : CONT TT Y) (K : CONT PosS PR) (kappa : CONT D R)
(a : A2) : CONT (BT (inr a)) R :=
kontE r a (ccomp K (posE a)) kappa.

Lemma subk_cont_kappa (r : CONT TT Y) (K : CONT PosS PR) (a : A2) :
is_continuous (P1 := KD) (P2 := CONT_DCPO (BT (inr a)) R)
  (fun kappa => subk r K kappa a).
Proof.
apply (into_cont KD (BT (inr a)) R). intro b.
exact (cont (fonc r (toT (fonc K (pos (inr a) b))))).
Qed.

Lemma subk_cont_K (r : CONT TT Y) (kappa : CONT D R) (a : A2) :
is_continuous (P1 := CONT_DCPO PosS PR) (P2 := CONT_DCPO (BT (inr a)) R)
  (fun K => subk r K kappa a).
Proof.
apply (into_cont (CONT_DCPO PosS PR) (BT (inr a)) R). intro b.
exact (subK_cont r kappa (pos (inr a) b)).
Qed.

Lemma subk_cont_r (K : CONT PosS PR) (kappa : CONT D R) (a : A2) :
is_continuous (P1 := EV) (P2 := CONT_DCPO (BT (inr a)) R)
  (fun r => subk r K kappa a).
Proof.
apply (into_cont EV (BT (inr a)) R). intro b.
exact (at2_cont (toT (fonc K (pos (inr a) b))) kappa).
Qed.

(* one step of the denotation, given the label and the subtrees *)
Definition brv (r : CONT TT Y) (l : LabS) (K : CONT PosS PR)
(kappa : CONT D R) : R :=
match l with
| existT _ o v =>
    match o return LabF SA LT D o -> R with
    | None => fun x => fonc kappa x
    | Some x =>
        match x return LabF SA LT D (Some x) -> R with
        | inl c =>
            match c return LabF SA LT D (Some (inl c)) -> R with
            | Callcc => fun h => core r h (kont r (kd K) kappa)
            | Abort => fun o => o
            end
        | inr a => fun u => tauAp a u (subk r K kappa a)
        end
    end v
end.

Definition Gv (r : CONT TT Y) (lo : LIFT LabS) (K : CONT PosS PR)
(kappa : CONT D R) : R :=
match lo with
| lift l => brv r l K kappa
| lbot => @bot R
end.

Lemma Gv_cont_kappa (r : CONT TT Y) (lo : LIFT LabS) (K : CONT PosS PR) :
is_continuous (P1 := KD) (P2 := R) (Gv r lo K).
Proof.
destruct lo as [([[[ | ] | a] | ] & v) | ]; cbn [Gv brv].
- exact (core_gen KD v (fun _ => r) (kont r (kd K))
    (cst_is_continuous (P1 := KD) (P2 := EV) r)
    (kont_cont_kappa r (kd K))).
- apply (cst_is_continuous (P1 := KD) (P2 := R)).
- exact (comp_is_continuous (P1 := KD) (P2 := CONT_DCPO (BT (inr a)) R)
    (P3 := R) (tauAp a v) (fun kappa => subk r K kappa a)
    (tauAp_cont_c a v) (subk_cont_kappa r K a)).
- exact (eval_at_continuous D R v).
- apply (cst_is_continuous (P1 := KD) (P2 := R)).
Qed.

Lemma brv_cont_K (r : CONT TT Y) (l : LabS) (kappa : CONT D R) :
is_continuous (P1 := CONT_DCPO PosS PR) (P2 := R)
  (fun K => brv r l K kappa).
Proof.
destruct l as ([[[ | ] | a] | ] & v); cbn [brv].
- exact (core_gen (CONT_DCPO PosS PR) v (fun _ => r)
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

Lemma brv_cont_l (r : CONT TT Y) (K : CONT PosS PR) (kappa : CONT D R) :
is_continuous (P1 := LabS) (P2 := R) (fun l => brv r l K kappa).
Proof.
apply (sg_case_continuous (option SA) (LabF SA LT D) R).
intros [[[ | ] | a] | ]; unfold sg; cbn [brv].
- exact (core_cont_h r (kont r (kd K) kappa)).
- exact (id_is_continuous (P := R)).
- exact (tauAp_cont_u a (subk r K kappa a)).
- exact (cont kappa).
Qed.

Local Abbreviation GD := (PROD_DCPO (LIFT_DCPO LabS) (CONT_DCPO PosS PR)).

Lemma Gv_cont_pair (r : CONT TT Y) (kappa : CONT D R) :
is_continuous (P1 := GD) (P2 := R)
  (fun c : LIFT LabS * CONT PosS PR => Gv r (fst c) (snd c) kappa).
Proof.
apply (argwise_continuous (A := LIFT_DCPO LabS) (B := CONT_DCPO PosS PR)
  (C := R) (fun c => Gv r (fst c) (snd c) kappa)).
- intros [l | ].
  + exact (brv_cont_K r l kappa).
  + exact (cst_is_continuous (P1 := CONT_DCPO PosS PR) (P2 := R)
      (@bot R)).
- intro K.
  exact (sext_continuous LabS R (fun l => brv r l K kappa)
    (brv_cont_l r K kappa)).
Qed.

Lemma Gv_cont_t (r : CONT TT Y) (kappa : CONT D R) :
is_continuous (P1 := TT) (P2 := R)
  (fun t => Gv r (RTS (ofT t)) (kidK (ofT t)) kappa).
Proof.
apply (comp_is_continuous (P1 := TT) (P2 := GD) (P3 := R)
  (fun c : LIFT LabS * CONT PosS PR => Gv r (fst c) (snd c) kappa)
  (fun t : TT => (RTS (ofT t), kidK (ofT t))) (Gv_cont_pair r kappa)).
apply (pairing_is_continuous TT (LIFT_DCPO LabS) (CONT_DCPO PosS PR)).
- exact (comp_is_continuous (P1 := TT) (P2 := PR) (P3 := LIFT_DCPO LabS)
    RTS ofT
    (Root_continuous SA LT BT D)
    (cont ofTC)).
- exact (comp_is_continuous (P1 := TT) (P2 := PR)
    (P3 := CONT_DCPO PosS PR) kidK ofT kidK_continuous (cont ofTC)).
Qed.

Lemma Gv_cont_r (lo : LIFT LabS) (K : CONT PosS PR) (kappa : CONT D R) :
is_continuous (P1 := EV) (P2 := R) (fun r => Gv r lo K kappa).
Proof.
destruct lo as [([[[ | ] | a] | ] & v) | ]; cbn [Gv brv].
- exact (core_gen EV v (fun r => r) (fun r => kont r (kd K) kappa)
    (id_is_continuous (P := EV)) (kont_cont_r (kd K) kappa)).
- apply (cst_is_continuous (P1 := EV) (P2 := R)).
- exact (comp_is_continuous (P1 := EV) (P2 := CONT_DCPO (BT (inr a)) R)
    (P3 := R) (tauAp a v) (fun r => subk r K kappa a)
    (tauAp_cont_c a v) (subk_cont_r K kappa a)).
- apply (cst_is_continuous (P1 := EV) (P2 := R)).
- apply (cst_is_continuous (P1 := EV) (P2 := R)).
Qed.

Definition PhiY (r : CONT TT Y) (t : TT) : CONT KD R :=
@Build_CONT KD R (Gv r (RTS (ofT t)) (kidK (ofT t)))
  (Gv_cont_kappa r (RTS (ofT t)) (kidK (ofT t))).

Lemma PhiY_cont (r : CONT TT Y) :
is_continuous (P1 := TT) (P2 := Y) (PhiY r).
Proof.
apply (into_cont TT KD R). intro kappa. exact (Gv_cont_t r kappa).
Qed.

Definition PhiC (r : CONT TT Y) : CONT TT Y :=
@Build_CONT TT Y (PhiY r) (PhiY_cont r).

Lemma PhiC_continuous : is_continuous (P1 := EV) (P2 := EV) PhiC.
Proof.
apply (into_cont EV TT Y). intro t.
apply (into_cont EV KD R (fun r => PhiY r t)). intro kappa.
exact (Gv_cont_r (RTS (ofT t)) (kidK (ofT t)) kappa).
Qed.

Definition ev_bot : CONT TT Y := cstC TT Y (cstC KD R (@bot R)).

Lemma ev_bot_least (f : CONT TT Y) : ord (p := EV) ev_bot f.
Proof.
intros t kappa. apply (@bot_least R).
Qed.

Definition EVC : CPO :=
{| dcpo_cpo := EV; bot := ev_bot; bot_least := ev_bot_least |}.

(* the denotation: a program and a continuation give a result *)
Definition evC : CONT TT Y := ffix (X := EVC) PhiC.

Definition evT (t : TT) (kappa : CONT D R) : R := fonc (fonc evC t) kappa.

Definition ev (m : PR) (kappa : CONT D R) : R := evT (toT m) kappa.

Lemma evT_eq (t : TT) (kappa : CONT D R) :
evT t kappa = Gv evC (RTS (ofT t)) (kidK (ofT t)) kappa.
Proof.
exact (f_equal (fun c : CONT TT Y => fonc (fonc c t) kappa)
  (eq_sym (ffix_fixpoint_eq (X := EVC) PhiC PhiC_continuous))).
Qed.

Definition evk (k : CONT D PR) (kappa : CONT D R) : CONT D R :=
kont evC k kappa.

Lemma evk_at (k : CONT D PR) (kappa : CONT D R) (d : D) :
fonc (evk k kappa) d = ev (fonc k d) kappa.
Proof.
reflexivity.
Qed.

(* the continuation b |-> ev (k b) kappa, on the responses of a *)
Definition evkE (a : A2) (k : CONT (BT (inr a)) PR) (kappa : CONT D R) :
CONT (BT (inr a)) R :=
kontE evC a k kappa.

(* the equations of ev *)
Lemma ev_fbot (kappa : CONT D R) : ev (fbot ST D) kappa = @bot R.
Proof.
unfold ev. rewrite evT_eq, gas_of_tree, rootS_bot. reflexivity.
Qed.

Lemma ev_pure (x : D) (kappa : CONT D R) :
ev (pure ST D x) kappa = fonc kappa x.
Proof.
unfold ev. rewrite evT_eq, gas_of_tree, rootP. reflexivity.
Qed.

Lemma ev_abort_node (o : R) (k : CONT EmptyB PR) (kappa : CONT D R) :
ev (impureC ST D (inl Abort) o k) kappa = o.
Proof.
unfold ev. rewrite evT_eq, gas_of_tree, rootS. reflexivity.
Qed.

Lemma kd_node (h : CONT KD TT) (k : CONT D PR) :
kd (kidK (impureC ST D (inl Callcc) h k)) = k.
Proof.
apply CONT_equal. extensionality d.
exact (kidS (inl Callcc) h k d).
Qed.

Lemma subk_node (r : CONT TT Y) (a : A2) (u : LT (inr a))
(k : CONT (BT (inr a)) PR) (kappa : CONT D R) :
subk r (kidK (impureC ST D (inr a) u k)) kappa a = kontE r a k kappa.
Proof.
apply CONT_equal. extensionality b.
change (fonc (fonc r (toT (KDS (impureC ST D (inr a) u k) (pos (inr a) b))))
  kappa = fonc (fonc r (toT (fonc k b))) kappa).
rewrite (kidS (inr a) u k b). reflexivity.
Qed.

Lemma ev_callcc (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
ev (callccK h k) kappa =
evT (fonc h (evk k kappa)) (evk k kappa).
Proof.
unfold ev at 1. rewrite evT_eq, gas_of_tree. unfold callccK.
rewrite rootS. cbn [lop sg Gv brv]. rewrite kd_node. reflexivity.
Qed.

(* an operation of the other signature is interpreted by tauE *)
Lemma ev_E_node (a : A2) (u : LT (inr a)) (k : CONT (BT (inr a)) PR)
(kappa : CONT D R) :
ev (impureC ST D (inr a) u k) kappa = tauAp a u (evkE a k kappa).
Proof.
unfold ev at 1. rewrite evT_eq, gas_of_tree, rootS.
cbn [lop sg Gv brv]. rewrite subk_node. reflexivity.
Qed.

Lemma core_mono (r r' : CONT TT Y) (h : CONT KD TT) (c c' : CONT D R) :
ord (p := EV) r r' -> (forall d, ord (p := R) (fonc c d) (fonc c' d)) ->
ord (p := R) (core r h c) (core r' h c').
Proof.
intros Hr Hc. unfold core.
assert (Ht : fonc h c <= fonc h c').
{ apply (continuous_implies_monotonic _ (cont h)). exact Hc. }
apply (trans (p := R) _ (fonc (fonc r' (fonc h c)) c));
  [exact (Hr _ c) | ].
apply (trans (p := R) _ (fonc (fonc r' (fonc h c')) c)).
- exact (continuous_implies_monotonic _ (cont r') _ _ Ht c).
- apply (continuous_implies_monotonic _
    (cont (fonc r' (fonc h c')))).
  exact Hc.
Qed.

(* one step of the denotation, on each kind of program *)
Section Steps.

Variable phi : CONT TT Y.

Lemma stp (m : PR) (kappa : CONT D R) :
fonc (fonc (PhiC phi) (toT m)) kappa = Gv phi (RTS m) (kidK m) kappa.
Proof.
change (Gv phi (RTS (ofT (toT m))) (kidK (ofT (toT m))) kappa =
  Gv phi (RTS m) (kidK m) kappa).
now rewrite gas_of_tree.
Qed.

Lemma stp_bot (kappa : CONT D R) :
fonc (fonc (PhiC phi) (toT (fbot ST D))) kappa = @bot R.
Proof.
rewrite stp, rootS_bot. reflexivity.
Qed.

Lemma stp_pure (x : D) (kappa : CONT D R) :
fonc (fonc (PhiC phi) (toT (pure ST D x))) kappa = fonc kappa x.
Proof.
rewrite stp, rootP. reflexivity.
Qed.

Lemma stp_abort (o : R) (k : CONT EmptyB PR) (kappa : CONT D R) :
fonc (fonc (PhiC phi) (toT (impureC ST D (inl Abort) o k))) kappa = o.
Proof.
rewrite stp, rootS. reflexivity.
Qed.

Lemma stp_callcc (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
fonc (fonc (PhiC phi) (toT (impureC ST D (inl Callcc) h k))) kappa =
core phi h (kont phi k kappa).
Proof.
rewrite stp, rootS. cbn [lop sg Gv brv]. rewrite kd_node. reflexivity.
Qed.

Lemma stp_E (a : A2) (u : LT (inr a)) (k : CONT (BT (inr a)) PR)
(kappa : CONT D R) :
fonc (fonc (PhiC phi) (toT (impureC ST D (inr a) u k))) kappa =
tauAp a u (kontE phi a k kappa).
Proof.
rewrite stp, rootS. cbn [lop sg Gv brv]. rewrite subk_node. reflexivity.
Qed.

End Steps.

Lemma evC_fix : PhiC evC = evC.
Proof.
exact (ffix_fixpoint_eq (X := EVC) PhiC PhiC_continuous).
Qed.

Lemma PhiC_mono (phi psi : CONT TT Y) :
ord (p := EV) phi psi -> ord (p := EV) (PhiC phi) (PhiC psi).
Proof.
exact (continuous_implies_monotonic _ PhiC_continuous phi psi).
Qed.

Lemma ev_callcc_core (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
ev (impureC ST D (inl Callcc) h k) kappa = core evC h (kont evC k kappa).
Proof.
exact (ev_callcc h k kappa).
Qed.

Lemma below_adm : admissible (X := EV) (fun phi => ord (p := EV) phi evC).
Proof.
exact (admissible_le (X := EV) (Y := EV) (fun phi => phi) evC
  (id_is_continuous (P := EV))).
Qed.

(* the approximations of ev, on a bind *)
Definition P1 (phi : CONT TT Y) : Prop :=
ord (p := EV) phi evC /\
forall (m : PR) (g : CONT D PR) (kappa : CONT D R),
  ord (p := R) (fonc (fonc phi (toT (fbind m g))) kappa)
    (ev m (evk g kappa)).

Definition P2 (phi : CONT TT Y) : Prop :=
ord (p := EV) phi evC /\
forall (m : PR) (g : CONT D PR) (kappa : CONT D R),
  ord (p := R) (fonc (fonc phi (toT m)) (evk g kappa))
    (ev (fbind m g) kappa).

Lemma P1_adm : admissible (X := EV) P1.
Proof.
apply (admissible_and EV); [exact below_adm | ].
apply (admissible_forall (X := EV)). intro m.
apply (admissible_forall (X := EV)). intro g.
apply (admissible_forall (X := EV)). intro kappa.
exact (admissible_le (X := EV) (Y := R) _ _
  (at2_cont (toT (fbind m g)) kappa)).
Qed.

Lemma P2_adm : admissible (X := EV) P2.
Proof.
apply (admissible_and EV); [exact below_adm | ].
apply (admissible_forall (X := EV)). intro m.
apply (admissible_forall (X := EV)). intro g.
apply (admissible_forall (X := EV)). intro kappa.
exact (admissible_le (X := EV) (Y := R) _ _
  (at2_cont (toT m) (evk g kappa))).
Qed.

Lemma P1_step (phi : CONT TT Y) : P1 phi -> P1 (PhiC phi).
Proof.
intros (Hle & IH).
assert (Hle' : ord (p := EV) (PhiC phi) evC).
{ rewrite <- evC_fix. now apply PhiC_mono. }
split; [exact Hle' | ].
intros m g kappa.
destruct (itree_cases ST D m) as [E | [(x & E) | (a & u & k & E)]]; subst m.
- rewrite fbind_fbot, stp_bot. apply (@bot_least R).
- rewrite fbind_pure, ev_pure. exact (Hle' (toT (fonc g x)) kappa).
- rewrite fbind_impureC. destruct a as [[ | ] | a].
  + rewrite stp_callcc, ev_callcc_core.
    apply core_mono; [exact Hle | ].
    intro d. exact (IH (fonc k d) g kappa).
  + rewrite stp_abort, ev_abort_node. apply (refl (p := R)).
  + rewrite stp_E, ev_E_node. apply tauAp_mono.
    intro b. exact (IH (fonc k b) g kappa).
Qed.

Lemma P2_step (phi : CONT TT Y) : P2 phi -> P2 (PhiC phi).
Proof.
intros (Hle & IH).
assert (Hle' : ord (p := EV) (PhiC phi) evC).
{ rewrite <- evC_fix. now apply PhiC_mono. }
split; [exact Hle' | ].
intros m g kappa.
destruct (itree_cases ST D m) as [E | [(x & E) | (a & u & k & E)]]; subst m.
- rewrite stp_bot. apply (@bot_least R).
- rewrite stp_pure, fbind_pure. apply (refl (p := R)).
- rewrite fbind_impureC. destruct a as [[ | ] | a].
  + rewrite stp_callcc, ev_callcc_core.
    apply core_mono; [exact Hle | ].
    intro d. exact (IH (fonc k d) g kappa).
  + rewrite stp_abort, ev_abort_node. apply (refl (p := R)).
  + rewrite stp_E, ev_E_node. apply tauAp_mono.
    intro b. exact (IH (fonc k b) g kappa).
Qed.

(* ev maps the bind of programs to the bind of the continuation monad *)
Theorem ev_bind (m : PR) (g : CONT D PR) (kappa : CONT D R) :
ev (fbind m g) kappa = ev m (evk g kappa).
Proof.
apply (antisym (p := R)).
- assert (H : P1 evC).
  { apply (ffix_ind (X := EVC) PhiC P1).
    - exact (continuous_implies_monotonic _ PhiC_continuous).
    - exact P1_adm.
    - split; [exact (ev_bot_least evC) | ].
      intros. apply (@bot_least R).
    - exact P1_step. }
  exact (proj2 H m g kappa).
- assert (H : P2 evC).
  { apply (ffix_ind (X := EVC) PhiC P2).
    - exact (continuous_implies_monotonic _ PhiC_continuous).
    - exact P2_adm.
    - split; [exact (ev_bot_least evC) | ].
      intros. apply (@bot_least R).
    - exact P2_step. }
  exact (proj2 H m g kappa).
Qed.

Local Abbreviation DC := (D).
Local Abbreviation CM := (cont_functor RV DC).
Local Abbreviation CM0 := (cont_functor RV).

(* the body h on the continuation c, as a computation *)
Definition Fh2 (h : CONT KD TT) (c : CONT D R) : CM :=
@Build_CONT KD R (evT (fonc h c)) (cont (fonc evC (fonc h c))).

Lemma Fh2_continuous (h : CONT KD TT) :
is_continuous (P1 := KD) (P2 := CM) (Fh2 h).
Proof.
apply (into_cont KD KD R). intro kappa.
apply (comp_is_continuous (P1 := KD) (P2 := Y) (P3 := R)
  (fun y : CONT KD R => fonc y kappa)
  (fun c : CONT D R => fonc evC (fonc h c))).
- exact (eval_at_continuous KD R kappa).
- exact (comp_is_continuous (P1 := KD) (P2 := TT) (P3 := Y) (fonc evC)
    (fonc h) (cont evC) (cont h)).
Qed.

(* the argument of the call/cc of the continuation monad *)
Definition Fh (h : CONT KD TT) : CONT KD CM :=
@Build_CONT KD CM (Fh2 h) (Fh2_continuous h).

(* Callcc is the call/cc of the continuation monad *)
Theorem ev_callcc_classical (h : CONT KD TT) (k : CONT D PR)
(kappa : CONT D R) :
ev (callccK h k) kappa =
fonc (CallccK.cont_callcck DC RV (Fh h) : CONT KD R) (evk k kappa).
Proof.
rewrite ev_callcc. reflexivity.
Qed.

(* the denotations of the programs k d *)
Definition evK (k : CONT D PR) : CONT D CM := ccomp evC (ccomp toTC k).

Lemma inner_evK (k : CONT D PR) (kappa : CONT D R) :
@inner RV DC DC (evK k) kappa = evk k kappa.
Proof.
apply CONT_equal. reflexivity.
Qed.

(* the same, with the sequencing of the continuation monad *)
Theorem ev_callcc_bind (h : CONT KD TT) (k : CONT D PR) :
(fonc evC (toT (callccK h k)) : CONT KD R) =
@cont_bind RV DC DC (CallccK.cont_callcck DC RV (Fh h)) (evK k).
Proof.
apply CONT_equal. extensionality kappa.
change (ev (callccK h k) kappa =
  fonc (CallccK.cont_callcck DC RV (Fh h) : CONT KD R)
    (@inner RV DC DC (evK k) kappa)).
rewrite inner_evK. apply ev_callcc_classical.
Qed.

(* with the continuation that returns *)
Lemma evk_ret (kappa : CONT D R) : evk (fret ST D) kappa = kappa.
Proof.
apply CONT_equal. extensionality d.
exact (ev_pure d kappa).
Qed.

Corollary ev_callcc_classical_ret (h : CONT KD TT) (kappa : CONT D R) :
ev (callccK h (fret ST D)) kappa =
fonc (CallccK.cont_callcck DC RV (Fh h) : CONT KD R) kappa.
Proof.
rewrite ev_callcc_classical, evk_ret. reflexivity.
Qed.

(* the call/cc side as effects in the continuation monad *)
Definition abortM1 (o : R) : CM0 EmptyB :=
cstC (CONT_DCPO EmptyB R) R o.

Lemma abortM1_continuous :
is_continuous (P1 := R) (P2 := CONT_DCPO (CONT_DCPO EmptyB R) R) abortM1.
Proof.
exact (cstC_continuous (CONT_DCPO EmptyB R) R).
Qed.

Definition callccM1 (h : CONT KD TT) : CM :=
CallccK.cont_callcck DC RV (Fh h).

Lemma callccM1_continuous :
is_continuous (P1 := HD) (P2 := CM) callccM1.
Proof.
apply (into_cont HD KD R). intro kappa.
apply (comp_is_continuous (P1 := HD) (P2 := Y) (P3 := R)
  (fun y : CONT KD R => fonc y kappa)
  (fun h : CONT KD TT => fonc evC (fonc h kappa))).
- exact (eval_at_continuous KD R kappa).
- exact (comp_is_continuous (P1 := HD) (P2 := TT) (P3 := Y) (fonc evC)
    (fun h : CONT KD TT => fonc h kappa) (cont evC)
    (eval_at_continuous KD TT kappa)).
Qed.

Definition cc_hd (a : ccop) : CONT (LT (inl a)) (NR (BT (inl a))) :=
match a as a' return CONT (LT (inl a')) (NR (BT (inl a'))) with
| Callcc => @Build_CONT HD CM callccM1 callccM1_continuous
| Abort => @Build_CONT R (CONT_DCPO (CONT_DCPO EmptyB R) R) abortM1
    abortM1_continuous
end.

(* the pair of the two interpretations *)
Definition evM : MONAD_MORPHISM (G_monad SA GL GB D) NR :=
sum_interp ccop A2 ccGL ccGB GL2 GB2 D NR cc_hd tauE.

Local Abbreviation hd := (sum_hd ccop A2 ccGL ccGB GL2 GB2 D NR cc_hd tauE).

(* an operation node, with its subtrees on the responses *)
Lemma vis_impureC (a : SA) (u : LT a) (k : CONT PosS PR) :
vis SA LT BT D a u k = impureC ST D a u (ccomp k (sgC SA BT a)).
Proof.
unfold impureC.
apply (NodeC_ext SA LT BT D (lop SA LT D a u)).
intros (a' & b) Hok. injection Hok as Hok. subst a'.
symmetry.
exact (sgext_at SA (fun a => BT a) PR a (fonc (ccomp k (sgC SA BT a))) b).
Qed.

(* ev on an operation node: the effect of the operation, then the subtrees *)
Lemma ev_node (a : SA) (u : LT a) (k : CONT (BT a) PR) :
(fonc evC (toT (impureC ST D a u k)) : CONT KD R) =
bind NR (BT a) D (fonc (hd a) u) (ccomp evC (ccomp toTC k)).
Proof.
destruct a as [[ | ] | a].
- exact (ev_callcc_bind u k).
- apply CONT_equal. extensionality kappa. exact (ev_abort_node u k kappa).
- apply CONT_equal. extensionality kappa.
  etransitivity; [exact (ev_E_node a u k kappa) | ].
  apply (f_equal (tauAp a u)). apply CONT_equal. reflexivity.
Qed.

(* ev is the pair of the two interpretations *)
Theorem evM_ev (m : PR) : (evM D m : CONT KD R) = fonc evC (toT m).
Proof.
symmetry.
apply (interp_unique_at SA LT BT NR hd D (ccomp evC toTC)).
- apply CONT_equal. extensionality kappa. exact (ev_fbot kappa).
- intro d. apply CONT_equal. extensionality kappa. exact (ev_pure d kappa).
- intros a u k. rewrite vis_impureC.
  etransitivity; [exact (ev_node a u (ccomp k (sgC SA BT a))) | ].
  f_equal. apply CONT_equal. reflexivity.
Qed.

Corollary evM_ev_at (m : PR) (kappa : CONT D R) :
fonc (evM D m : CONT KD R) kappa = ev m kappa.
Proof.
now rewrite evM_ev.
Qed.

(* on the operations of the other signature, it is tauE *)
Theorem evM_E (a : A2) (u : LT (inr a)) :
evM (BT (inr a)) (trigger SA LT BT (inr a) u) = fonc (tauE a) u.
Proof.
exact (sum_interp_right ccop A2 ccGL ccGB GL2 GB2 D NR cc_hd tauE a u).
Qed.

(* on Callcc, the call/cc of the continuation monad *)
Theorem evM_callcc (h : CONT KD TT) :
evM D (trigger SA LT BT (inl Callcc) h) =
CallccK.cont_callcck DC RV (Fh h).
Proof.
exact (sum_interp_left ccop A2 ccGL ccGB GL2 GB2 D NR cc_hd tauE Callcc h).
Qed.

(* on Abort, the computation that results o *)
Theorem evM_abort (o : R) :
evM EmptyB (trigger SA LT BT (inl Abort) o) = abortM1 o.
Proof.
exact (sum_interp_left ccop A2 ccGL ccGB GL2 GB2 D NR cc_hd tauE Abort o).
Qed.

(* it is the only morphism with these values on the operations *)
Theorem evM_unique (theta : MONAD_MORPHISM (G_monad SA GL GB D) NR) :
(forall (a : ccop) (u : LT (inl a)),
  theta (BT (inl a)) (trigger SA LT BT (inl a) u) = fonc (cc_hd a) u) ->
(forall (a : A2) (u : LT (inr a)),
  theta (BT (inr a)) (trigger SA LT BT (inr a) u) = fonc (tauE a) u) ->
forall (E : DCPO) t, theta E t = evM E t.
Proof.
exact (sum_interp_unique ccop A2 ccGL ccGB GL2 GB2 D NR cc_hd tauE theta).
Qed.

(* Callcc alone, with argument h *)
Definition ccT (h : CONT KD TT) : PR := trigger SA LT BT (inl Callcc) h.

Definition ccC : CONT HD PR :=
@Build_CONT HD PR ccT (@trigger_continuous SA LT BT (inl Callcc)).

(* abort, as a continuous function of the result *)
Definition abortKC : CONT R PR :=
@Build_CONT R PR abortK (impureC_continuous_u ST D (inl Abort) emptyK).

(* d |-> abort (k d) *)
Definition thrk (k : CONT D R) : CONT D PR := ccomp abortKC k.

(* the equations of call/cc *)
Inductive cc_eqn : forall E : DCPO,
  G_monad SA GL GB D E -> G_monad SA GL GB D E -> Prop :=
| cc_const : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT m) ->
    cc_eqn D (ccT h) m
| cc_bind_esc : forall (h : CONT KD TT) (m : PR),
    (forall k, fonc h k = toT (fbind m (thrk k))) ->
    cc_eqn D (ccT h) m.

(* an operation node is its trigger followed by its continuation *)
Lemma impureC_trig (E : DCPO) (a : SA) (u : LT a)
(k : CONT (BT a) (Compat.itree ST E)) :
impureC ST E a u k = fbind (trig ST a u) k.
Proof.
unfold impureC, fbind, trig. rewrite vis_trigger.
apply (f_equal (fun c => cont_fun (bindC SA LT BT (BT a) E c)
  (trigger SA LT BT a u))).
apply CONT_equal. extensionality b.
exact (sgext_at SA (fun a => BT a) (Compat.itree ST E) a (fonc k) b).
Qed.

Lemma callccK_ccT (h : CONT KD TT) (k : CONT D PR) :
callccK h k = fbind (ccT h) k.
Proof.
exact (impureC_trig D (inl Callcc) h k).
Qed.

Lemma ccT_callccK (h : CONT KD TT) : ccT h = callccK h (fret ST D).
Proof.
rewrite callccK_ccT. symmetry. apply fbind_fret_right.
Qed.

(* programs with the same ev have the same image by evM *)
Lemma evM_ext (m1 m2 : PR) :
(forall kappa, ev m1 kappa = ev m2 kappa) -> evM D m1 = evM D m2.
Proof.
intro H.
change (@eq (CONT KD R) (evM D m1) (evM D m2)).
rewrite !evM_ev. apply CONT_equal. extensionality kappa. exact (H kappa).
Qed.

(* evM satisfies the equations of call/cc *)
Theorem evM_cc_eqn (E : DCPO) (m1 m2 : G_monad SA GL GB D E) :
cc_eqn E m1 m2 -> evM E m1 = evM E m2.
Proof.
intro H.
destruct H as [h m Hh | h m Hh];
  apply evM_ext; intro kappa; rewrite ccT_callccK, ev_callcc, Hh, evk_ret.
- reflexivity.
- change (ev (fbind m (thrk kappa)) kappa = ev m kappa).
  rewrite ev_bind. f_equal.
  apply CONT_equal. extensionality d. rewrite evk_at.
  apply ev_abort_node.
Qed.

(* the congruence generated by the equations of call/cc *)
Definition cc_cong : forall E : DCPO,
  G_monad SA GL GB D E -> G_monad SA GL GB D E -> Prop :=
@mcong (G_monad SA GL GB D) cc_eqn.

(* congruent programs have the same image by evM *)
Theorem cc_cong_sound (E : DCPO) (m1 m2 : G_monad SA GL GB D E) :
cc_cong E m1 m2 -> evM E m1 = evM E m2.
Proof.
exact (@cong_sound (G_monad SA GL GB D) cc_eqn NR evM evM_cc_eqn E m1 m2).
Qed.

(* congruent programs have the same ev *)
Corollary cc_cong_ev (m1 m2 : PR) (kappa : CONT D R) :
cc_cong D m1 m2 -> ev m1 kappa = ev m2 kappa.
Proof.
intro H. rewrite <- !evM_ev_at. now rewrite (cc_cong_sound D m1 m2 H).
Qed.

(* the congruence goes under bind *)
Lemma cc_cong_bind (E F : DCPO) (m1 m2 : Compat.itree ST E)
(f1 f2 : CONT E (Compat.itree ST F)) :
cc_cong E m1 m2 -> (forall x, cc_cong F (fonc f1 x) (fonc f2 x)) ->
cc_cong F (fbind m1 f1) (fbind m2 f2).
Proof.
exact (@cong_bind (G_monad SA GL GB D) cc_eqn E F m1 m2 f1 f2).
Qed.

(* nothing follows a abort *)
Lemma fbind_abortK (o : R) (g : CONT D PR) : fbind (abortK o) g = abortK o.
Proof.
unfold abortK. rewrite fbind_impureC. f_equal.
apply CONT_equal. extensionality z. destruct z.
Qed.

(* a body that starts by aborting k x abandons the rest, which may depend on k *)
Theorem cc_escape (h : CONT KD TT) (x : D) (g : CONT D R -> CONT D PR) :
(forall k, fonc h k = toT (fbind (abortK (fonc k x)) (g k))) ->
cc_cong D (ccT h) (pure ST D x).
Proof.
intro Hh. apply cong_eqn. apply cc_bind_esc. intro k.
rewrite Hh, fbind_abortK, fbind_pure. reflexivity.
Qed.

End CallccKGen.
