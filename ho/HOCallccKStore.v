From Stdlib Require Import FunctionalExtensionality Arith Lia.
From HO Require Export HOCallccK StateItree.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* call/cc, a store of escape functions, and output: a sum of three effects *)
Section CallccStore.

(* the values returned by programs *)
Variable D : DCPO.

(* stored functions: from values to programs *)
Definition escA : PADM := fun_padm (const_adm D) par_padm.

Local Abbreviation OUT := (Compat.itree OutSig D).

(* a store of escape functions: State whose states are functions from values to programs *)
Definition sGL : sname -> ADM := stGL escA.
Definition sGB : sname -> ADM := stGB escA.

(* results: from stores to output trees *)
Definition ansA : PADM := fun_padm escA (const_padm (OUTP D)).

(* the other operations: the store and the output *)
Local Abbreviation A2 := (sname + pop)%type.
Local Abbreviation GL2 := (GL12 sname pop sGL pGL).
Local Abbreviation GB2 := (GB12 sname pop sGB pGB).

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

(* escape functions and stores, results, continuations *)
Local Abbreviation ED := (CONT_DCPO D TT).
Local Abbreviation R := (pob ansA TP).
Local Abbreviation RF := (CONT_DCPO ED OUT).
Local Abbreviation KD := (CONT_DCPO D R).
Local Abbreviation CMS := (NR D ansA A2 GL2 GB2).

(* printing, on results *)
Definition printC (n : nat) : CONT OUT OUT :=
@Build_CONT OUT OUT (print D n) (print_continuous D n).

Definition prR (n : nat) : CONT R R :=
@Build_CONT R R (fun X : CONT ED OUT => ccomp (printC n) X)
  (ccomp_continuous_arg ED OUT OUT (printC n)).

(* the result X run from the store e, whatever the current store *)
Definition putv (X : CONT ED OUT) (e : CONT D TT) : CONT ED OUT :=
cstC ED OUT (fonc X e).

Lemma putv_cont_X (e : CONT D TT) :
is_continuous (P1 := R) (P2 := R) (fun X : CONT ED OUT => putv X e).
Proof.
exact (comp_is_continuous (P1 := RF) (P2 := OUT) (P3 := RF)
  (cstC ED OUT) (fun X : CONT ED OUT => fonc X e)
  (cstC_continuous ED OUT) (eval_at_continuous ED OUT e)).
Qed.

Lemma putv_cont_e (X : CONT ED OUT) :
is_continuous (P1 := ED) (P2 := R) (putv X).
Proof.
exact (comp_is_continuous (P1 := ED) (P2 := OUT) (P3 := RF)
  (cstC ED OUT) (fonc X) (cstC_continuous ED OUT) (cont X)).
Qed.

(* Put in the continuation monad: continue from the new store *)
Definition putM1 (e : CONT D TT) : CONT (CONT_DCPO U R) R :=
@Build_CONT (CONT_DCPO U R) R (fun c : CONT U R => putv (fonc c tt) e)
  (comp_is_continuous (P1 := CONT_DCPO U R) (P2 := R) (P3 := R)
     (fun X : CONT ED OUT => putv X e) (fun c : CONT U R => fonc c tt)
     (putv_cont_X e) (eval_at_continuous U R tt)).

Lemma putM1_continuous :
is_continuous (P1 := ED) (P2 := CONT_DCPO (CONT_DCPO U R) R) putM1.
Proof.
apply (into_cont ED (CONT_DCPO U R) R). intro c.
exact (putv_cont_e (fonc c tt)).
Qed.

(* the result of the continuation at the current store, run from that store *)
Lemma getv_cont (c : CONT ED R) :
is_continuous (P1 := ED) (P2 := OUT)
  (fun s : CONT D TT => fonc (fonc c s : CONT ED OUT) s).
Proof.
apply (comp_is_continuous (P1 := ED) (P2 := PROD_DCPO RF ED) (P3 := OUT)
  eval (fun s : CONT D TT => (fonc c s : CONT ED OUT, s))
  (eval_is_continuous (A := ED) (B := OUT))).
apply (pairing_is_continuous ED RF ED);
  [exact (cont c) | exact (id_is_continuous (P := ED))].
Qed.

Definition getv (c : CONT ED R) : CONT ED OUT :=
@Build_CONT ED OUT _ (getv_cont c).

Lemma getv_continuous :
is_continuous (P1 := CONT_DCPO ED R) (P2 := R) getv.
Proof.
apply (into_cont (CONT_DCPO ED R) ED OUT). intro s.
exact (comp_is_continuous (P1 := CONT_DCPO ED R) (P2 := RF) (P3 := OUT)
  (fun X : CONT ED OUT => fonc X s) (fun c : CONT ED R => fonc c s)
  (eval_at_continuous ED OUT s) (eval_at_continuous ED R s)).
Qed.

(* Get in the continuation monad: pass the store to the continuation *)
Definition getM1 (_ : unit) : CONT (CONT_DCPO ED R) R :=
@Build_CONT (CONT_DCPO ED R) R getv getv_continuous.

(* Print in the continuation monad: print, then continue *)
Definition printM1 (n : nat) : CONT (CONT_DCPO U R) R :=
@Build_CONT (CONT_DCPO U R) R (fun c : CONT U R => fonc (prR n) (fonc c tt))
  (comp_is_continuous (P1 := CONT_DCPO U R) (P2 := R) (P3 := R)
     (fonc (prR n)) (fun c : CONT U R => fonc c tt) (cont (prR n))
     (eval_at_continuous U R tt)).

(* the interpretation of the store *)
Definition tauS (a : sname) :
CONT (LT (inr (inl a))) (CMS (BT (inr (inl a)))) :=
match a as a' return
  CONT (LT (inr (inl a'))) (CMS (BT (inr (inl a')))) with
| Put => @Build_CONT ED (CONT_DCPO (CONT_DCPO U R) R) putM1
    putM1_continuous
| Get => @Build_CONT U (CONT_DCPO (CONT_DCPO ED R) R) getM1
    (@from_discrete_cont unit (CONT_DCPO (CONT_DCPO ED R) R) getM1)
end.

(* the interpretation of the output *)
Definition tauO (a : pop) :
CONT (LT (inr (inr a))) (CMS (BT (inr (inr a)))) :=
match a as a' return
  CONT (LT (inr (inr a'))) (CMS (BT (inr (inr a')))) with
| CPrint => @Build_CONT (discrete_DCPO nat) (CONT_DCPO (CONT_DCPO U R) R)
    printM1 (@from_discrete_cont nat (CONT_DCPO (CONT_DCPO U R) R) printM1)
end.

(* the pair of the two interpretations *)
Definition tauSO (a : A2) : CONT (LT (inr a)) (CMS (BT (inr a))) :=
match a as a' return CONT (LT (inr a')) (CMS (BT (inr a'))) with
| inl s => tauS s
| inr p => tauO p
end.

(* the generic development, at this signature *)
Definition evC : CONT TT (CONT_DCPO KD R) :=
CallccKGen.evC D ansA A2 GL2 GB2 tauSO.
Definition evT (t : TT) (kappa : CONT D R) : R :=
CallccKGen.evT D ansA A2 GL2 GB2 tauSO t kappa.
Definition ev (m : PR) (kappa : CONT D R) : R :=
CallccKGen.ev D ansA A2 GL2 GB2 tauSO m kappa.
Definition evk (k : CONT D PR) (kappa : CONT D R) : CONT D R :=
CallccKGen.evk D ansA A2 GL2 GB2 tauSO k kappa.
Definition thrC : CONT R TT := CallccKGen.thrC D ansA A2 GL2 GB2.
Definition callccK (h : CONT KD TT) (k : CONT D PR) : PR :=
CallccKGen.callccK D ansA A2 GL2 GB2 h k.
Definition abortK (o : R) : PR := CallccKGen.abortK D ansA A2 GL2 GB2 o.

(* the result of a program, from a store *)
Definition evs (m : PR) (kappa : CONT D R) (s : CONT D TT) : OUT :=
fonc (ev m kappa : CONT ED OUT) s.

(* programs *)
Definition putK (e : CONT D TT) (m : PR) : PR :=
impureC ST D (inr (inl Put)) e (cstC U PR m).
Definition getK (k : CONT ED PR) : PR :=
impureC ST D (inr (inl Get)) tt k.
Definition printK (n : nat) (m : PR) : PR :=
impureC ST D (inr (inr CPrint)) n (cstC U PR m).

(* the equations of ev *)
Lemma ev_fbot (kappa : CONT D R) : ev (fbot ST D) kappa = @bot R.
Proof.
exact (CallccKGen.ev_fbot D ansA A2 GL2 GB2 tauSO kappa).
Qed.

Lemma ev_pure (x : D) (kappa : CONT D R) :
ev (pure ST D x) kappa = fonc kappa x.
Proof.
exact (CallccKGen.ev_pure D ansA A2 GL2 GB2 tauSO x kappa).
Qed.

Lemma ev_abort_node (o : R) (k : CONT EmptyB PR) (kappa : CONT D R) :
ev (impureC ST D (inl Abort) o k) kappa = o.
Proof.
exact (CallccKGen.ev_abort_node D ansA A2 GL2 GB2 tauSO o k kappa).
Qed.

Lemma ev_print_node (n : nat) (k : CONT U PR) (kappa : CONT D R) :
ev (impureC ST D (inr (inr CPrint)) n k) kappa =
fonc (prR n) (ev (fonc k tt) kappa).
Proof.
exact (CallccKGen.ev_E_node D ansA A2 GL2 GB2 tauSO (inr CPrint) n k kappa).
Qed.

Lemma evs_print (n : nat) (m : PR) (kappa : CONT D R) (s : CONT D TT) :
evs (printK n m) kappa s = print D n (evs m kappa s).
Proof.
unfold evs, printK. rewrite ev_print_node. reflexivity.
Qed.

(* Put continues from the new store *)
Lemma evs_put_node (e : CONT D TT) (k : CONT U PR) (kappa : CONT D R)
(s : CONT D TT) :
evs (impureC ST D (inr (inl Put)) e k) kappa s = evs (fonc k tt) kappa e.
Proof.
unfold evs.
rewrite (CallccKGen.ev_E_node D ansA A2 GL2 GB2 tauSO (inl Put) e k kappa
  : ev (impureC ST D (inr (inl Put)) e k) kappa = _).
reflexivity.
Qed.

(* Get passes the store to its continuation *)
Lemma evs_get_node (k : CONT ED PR) (kappa : CONT D R) (s : CONT D TT) :
evs (impureC ST D (inr (inl Get)) tt k) kappa s = evs (fonc k s) kappa s.
Proof.
unfold evs.
rewrite (CallccKGen.ev_E_node D ansA A2 GL2 GB2 tauSO (inl Get) tt k kappa
  : ev (impureC ST D (inr (inl Get)) tt k) kappa = _).
reflexivity.
Qed.

Lemma ev_callcc (h : CONT KD TT) (k : CONT D PR) (kappa : CONT D R) :
ev (callccK h k) kappa = evT (fonc h (evk k kappa)) (evk k kappa).
Proof.
exact (CallccKGen.ev_callcc D ansA A2 GL2 GB2 tauSO h k kappa).
Qed.

(* ev maps the bind of programs to the bind of the continuation monad *)
Theorem ev_bind (m : PR) (g : CONT D PR) (kappa : CONT D R) :
ev (fbind m g) kappa = ev m (evk g kappa).
Proof.
exact (CallccKGen.ev_bind D ansA A2 GL2 GB2 tauSO m g kappa).
Qed.

(* ev is the pair of the interpretations of call/cc, the store, the output *)
Definition evM : MONAD_MORPHISM (G_monad SA GL GB D) CMS :=
CallccKGen.evM D ansA A2 GL2 GB2 tauSO.

Theorem evM_ev (m : PR) (kappa : CONT D R) :
fonc (evM D m : CONT KD R) kappa = ev m kappa.
Proof.
exact (CallccKGen.evM_ev_at D ansA A2 GL2 GB2 tauSO m kappa).
Qed.

Theorem evM_put (e : CONT D TT) :
evM U (trigger SA LT BT (inr (inl Put)) e) = putM1 e.
Proof.
exact (CallccKGen.evM_E D ansA A2 GL2 GB2 tauSO (inl Put) e).
Qed.

Theorem evM_get :
evM (BT (inr (inl Get))) (trigger SA LT BT (inr (inl Get)) tt) = getM1 tt.
Proof.
exact (CallccKGen.evM_E D ansA A2 GL2 GB2 tauSO (inl Get) tt).
Qed.

Theorem evM_print (n : nat) :
evM U (trigger SA LT BT (inr (inr CPrint)) n) = printM1 n.
Proof.
exact (CallccKGen.evM_E D ansA A2 GL2 GB2 tauSO (inr CPrint) n).
Qed.

(* the output operations, as operations of the programs *)
Definition hdO (a : sA OutSig) :
CONT (sL OutSig a) (G_monad SA GL GB D (sB OutSig a)) :=
@Build_CONT (sL OutSig a) (G_monad SA GL GB D (sB OutSig a))
  (trigger SA LT BT (inr (inr CPrint)))
  (@trigger_continuous SA LT BT (inr (inr CPrint))).

(* the injection of the output trees into the programs *)
Definition injO : MONAD_MORPHISM (Compat.itree_monad OutSig) (G_monad SA GL GB D) :=
interp_mor (sA OutSig) (sL OutSig) (sB OutSig) (G_monad SA GL GB D) hdO.

Definition injOC (A : DCPO) : CONT (Compat.itree OutSig A) (Compat.itree ST A) :=
HO.Free.interp (sA OutSig) (sL OutSig) (sB OutSig) (G_monad SA GL GB D) hdO A.

Lemma injO_bot (A : DCPO) : injO A (fbot OutSig A) = fbot ST A.
Proof.
exact (interp_strict (sA OutSig) (sL OutSig) (sB OutSig) (G_monad SA GL GB D)
  hdO A).
Qed.

Lemma injO_pure (A : DCPO) (y : A) : injO A (pure OutSig A y) = pure ST A y.
Proof.
exact (interp_ret (sA OutSig) (sL OutSig) (sB OutSig) (G_monad SA GL GB D)
  hdO A y).
Qed.

Lemma injO_node (A : DCPO) (n : nat) (k : CONT U (Compat.itree OutSig A)) :
injO A (impureC OutSig A tt n k) =
impureC ST A (inr (inr CPrint)) n (ccomp (injOC A) k).
Proof.
etransitivity;
  [exact (interp_mor_vis (sA OutSig) (sL OutSig) (sB OutSig)
     (G_monad SA GL GB D) hdO A tt n k) | ].
symmetry. exact (CallccKGen.impureC_trig D ansA A2 GL2 GB2 A (inr (inr CPrint))
  n (ccomp (injOC A) k)).
Qed.

(* the result from a store is continuous in the program *)
Lemma evs_cont (kappa : CONT D R) (s : CONT D TT) :
is_continuous (P1 := PR) (P2 := OUT) (fun m => evs m kappa s).
Proof.
apply (comp_is_continuous (P1 := PR) (P2 := R) (P3 := OUT)
  (fun X : CONT ED OUT => fonc X s) (fun m => ev m kappa)
  (eval_at_continuous ED OUT s)).
exact (comp_is_continuous (P1 := PR) (P2 := TT) (P3 := R)
  (fun t => evT t kappa) toT
  (comp_is_continuous (P1 := TT) (P2 := CONT_DCPO KD R) (P3 := R)
     (fun y : CONT KD R => fonc y kappa) (fonc evC)
     (eval_at_continuous KD R kappa) (cont evC))
  (cont (gfoldTC SA GL GB D))).
Qed.

(* the results of the programs k y from the store s *)
Definition evsk (A : DCPO) (k : CONT A PR) (kappa : CONT D R) (s : CONT D TT) :
CONT A OUT :=
@Build_CONT A OUT (fun y => evs (fonc k y) kappa s)
  (comp_is_continuous (P1 := A) (P2 := PR) (P3 := OUT)
     (fun m => evs m kappa s) (fonc k) (evs_cont kappa s) (cont k)).

Lemma evs_print_node (n : nat) (k : CONT U PR) (kappa : CONT D R)
(s : CONT D TT) :
evs (impureC ST D (inr (inr CPrint)) n k) kappa s =
print D n (evs (fonc k tt) kappa s).
Proof.
unfold evs. rewrite ev_print_node. reflexivity.
Qed.

(* an output tree prints, and passes the store unchanged to its continuation *)
Theorem evs_injO (A : DCPO) (a : Compat.itree OutSig A) (k : CONT A PR)
(kappa : CONT D R) (s : CONT D TT) :
evs (fbind (injO A a) k) kappa s = fbind a (evsk A k kappa s).
Proof.
revert a.
apply (itree_eq_ind OutSig A OUT
  (fun a => evs (fbind (injO A a) k) kappa s)
  (fun a => fbind a (evsk A k kappa s))).
- exact (comp_is_continuous (P1 := Compat.itree OutSig A) (P2 := PR)
    (P3 := OUT) (fun m => evs m kappa s) (fun a => fbind (fonc (injOC A) a) k)
    (evs_cont kappa s)
    (comp_is_continuous (P1 := Compat.itree OutSig A)
       (P2 := Compat.itree ST A) (P3 := PR) (fun m => fbind m k)
       (fonc (injOC A)) (@fbind_is_continuous_fst ST A D k) (cont (injOC A)))).
- exact (@fbind_is_continuous_fst OutSig A D (evsk A k kappa s)).
- rewrite injO_bot, !fbind_fbot. unfold evs. rewrite ev_fbot. reflexivity.
- intro y. rewrite injO_pure, !fbind_pure. reflexivity.
- intros [] n k' IH.
  rewrite injO_node, !fbind_impureC, evs_print_node.
  change (print D n (evs (fbind (injO A (fonc k' tt)) k) kappa s) =
    impureC OutSig D tt n
      (ccomp (bindC (sA OutSig) (sL OutSig) (sB OutSig) A D
         (evsk A k kappa s)) k')).
  rewrite IH. unfold print. f_equal.
  apply CONT_equal. extensionality u. destruct u. reflexivity.
Qed.

Lemma fbind_injO_pure (A : DCPO) (y : A) (k : CONT A PR) :
fbind (injO A (pure OutSig A y)) k = fonc k y.
Proof.
rewrite injO_pure. apply fbind_pure.
Qed.

Lemma fbind_injO_print (A : DCPO) (n : nat) (a : Compat.itree OutSig A)
(k : CONT A PR) :
fbind (injO A (print A n a)) k = printK n (fbind (injO A a) k).
Proof.
unfold print. rewrite injO_node, fbind_impureC. unfold printK. f_equal.
apply CONT_equal. extensionality u. destruct u. reflexivity.
Qed.

Lemma fbind_printK (n : nat) (m : PR) (k : CONT D PR) :
fbind (printK n m) k = printK n (fbind m k).
Proof.
unfold printK. rewrite fbind_impureC. f_equal.
apply CONT_equal. extensionality u. destruct u. reflexivity.
Qed.

(* the body: store d |-> abort (k d), then return y *)
Lemma putB_continuous (y : D) :
is_continuous (P1 := KD) (P2 := TT)
  (fun k : CONT D R => toT (putK (ccomp thrC k) (pure ST D y))).
Proof.
exact (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := TT) toT
  (fun k : CONT D R =>
     impureC ST D (inr (inl Put)) (ccomp thrC k) (cstC U PR (pure ST D y)))
  (cont (gfoldTC SA GL GB D))
  (comp_is_continuous (P1 := KD) (P2 := ED) (P3 := PR)
     (fun e : CONT D TT =>
        impureC ST D (inr (inl Put)) e (cstC U PR (pure ST D y)))
     (fun k : CONT D R => ccomp thrC k)
     (impureC_continuous_u ST D (inr (inl Put)) (cstC U PR (pure ST D y)))
     (ccomp_continuous_arg D R TT thrC))).
Qed.

Definition putB (y : D) : CONT KD TT :=
@Build_CONT KD TT (fun k : CONT D R => toT (putK (ccomp thrC k) (pure ST D y)))
  (putB_continuous y).

(* the continuation y |-> put f; return y *)
Lemma putK_continuous (f : CONT D TT) :
is_continuous (P1 := PR) (P2 := PR) (putK f).
Proof.
exact (comp_is_continuous (P1 := PR) (P2 := CONT_DCPO U PR) (P3 := PR)
  (impureC ST D (inr (inl Put)) f) (cstC U PR)
  (impureC_continuous_k ST D (inr (inl Put)) f) (cstC_continuous U PR)).
Qed.

Definition putRet (f : CONT D TT) : CONT D PR :=
@Build_CONT D PR (fun y => putK f (pure ST D y))
  (comp_is_continuous (P1 := D) (P2 := PR) (P3 := PR) (putK f) (pure ST D)
     (putK_continuous f) (pure_is_continuous ST D)).

(* callcc (fun e => put e; return x) >>= K runs K x with that escape stored *)
Lemma evs_putB (x : D) (K : CONT D PR) (kappa : CONT D R) (s : CONT D TT) :
evs (callccK (putB x) K) kappa s =
evs (fonc K x) kappa (ccomp thrC (evk K kappa)).
Proof.
unfold evs at 1. rewrite ev_callcc.
change (evs (putK (ccomp thrC (evk K kappa)) (pure ST D x)) (evk K kappa) s =
  evs (fonc K x) kappa (ccomp thrC (evk K kappa))).
unfold putK. rewrite evs_put_node.
change (evs (pure ST D x) (evk K kappa) (ccomp thrC (evk K kappa)) =
  evs (fonc K x) kappa (ccomp thrC (evk K kappa))).
unfold evs. rewrite ev_pure. reflexivity.
Qed.

(* calling that stored escape function on v runs K v instead *)
Lemma evs_get_esc (K : CONT D PR) (v : D) (k : CONT ED PR) (g : CONT D PR)
(kappa : CONT D R) :
(forall e, fonc k e = fbind (ofT (fonc e v)) g) ->
evs (getK k) kappa (ccomp thrC (evk K kappa)) =
evs (fonc K v) kappa (ccomp thrC (evk K kappa)).
Proof.
intro Hk. unfold getK. rewrite evs_get_node, Hk.
change (evs (fbind (ofT (toT (abortK (fonc (evk K kappa) v)))) g) kappa
  (ccomp thrC (evk K kappa)) =
  evs (fonc K v) kappa (ccomp thrC (evk K kappa))).
rewrite gas_of_tree. unfold abortK, CallccKGen.abortK. rewrite fbind_impureC.
unfold evs. rewrite ev_abort_node. reflexivity.
Qed.

End CallccStore.

(* a loop without recursion: the escape function is stored, then called *)
Section Loop.

Local Abbreviation N := (discrete_DCPO nat).
Local Abbreviation OUT := (Compat.itree OutSig N).
Local Abbreviation A2 := (sname + pop)%type.
Local Abbreviation GL2 := (GL12 sname pop (sGL N) pGL).
Local Abbreviation GB2 := (GB12 sname pop (sGB N) pGB).
Local Abbreviation SA := (ccop + A2)%type.
Local Abbreviation GL := (GL12 ccop A2 (ccGL N (ansA N)) GL2).
Local Abbreviation GB := (GB12 ccop A2 (ccGB N) GB2).
Local Abbreviation TP :=
  (T12 ccop A2 (ccGL N (ansA N)) (ccGB N) GL2 GB2 N).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation ST := (GSigT SA GL GB N).
Local Abbreviation PR := (Compat.itree ST N).
Local Abbreviation toT := (gof_tree SA GL GB N).
Local Abbreviation ofT := (gas_tree SA GL GB N).
Local Abbreviation toTC := (gfoldTC SA GL GB N).
Local Abbreviation ofTC := (gunfoldTC SA GL GB N).
Local Abbreviation ED := (CONT_DCPO N TT).
Local Abbreviation R := (pob (ansA N) TP).
Local Abbreviation KD := (CONT_DCPO N R).

(* the final continuation: return the value, whatever the store *)
Definition kap0 : CONT N R :=
@Build_CONT N R (fun x : nat => cstC ED OUT (pure OutSig N x))
  (@from_discrete_cont nat R _).

(* the body of Callcc: store d |-> abort (k d), return 0 *)
Definition lbody (k : CONT N R) : TT := toT (putK N (ccomp (thrC N) k) (pure ST N 0)).

Lemma lbody_continuous : is_continuous (P1 := KD) (P2 := TT) lbody.
Proof.
exact (comp_is_continuous (P1 := KD) (P2 := PR) (P3 := TT) toT
  (fun k : CONT N R =>
     impureC ST N (inr (inl Put)) (ccomp (thrC N) k) (cstC U PR (pure ST N 0)))
  (cont toTC)
  (comp_is_continuous (P1 := KD) (P2 := ED) (P3 := PR)
     (fun e : CONT N TT =>
        impureC ST N (inr (inl Put)) e (cstC U PR (pure ST N 0)))
     (fun k : CONT N R => ccomp (thrC N) k)
     (impureC_continuous_u ST N (inr (inl Put)) (cstC U PR (pure ST N 0)))
     (ccomp_continuous_arg N R TT (thrC N)))).
Qed.

Definition lbodyC : CONT KD TT := @Build_CONT KD TT lbody lbody_continuous.

(* call the escape function e on x + 1 *)
Definition resume (x : nat) : CONT ED PR :=
ccomp ofTC
  (@Build_CONT ED TT (fun e : CONT N TT => fonc e (S x))
     (eval_at_continuous N TT (S x))).

(* the bound of the loop *)
Variable n : nat.

(* print x; below n, call the stored escape function on x + 1 *)
Definition lk (x : nat) : PR :=
printK N x (if x <? n then getK N (resume x) else pure ST N x).

Definition lkC : CONT N PR :=
@Build_CONT N PR lk (@from_discrete_cont nat PR lk).

(* x <- callcc (fun k => put (abort o k); return 0); print x; ... *)
Definition loop_prog : PR := callccK N lbodyC lkC.

Definition kap1 : CONT N R := evk N lkC kap0.

Definition esc1 : CONT N TT := ccomp (thrC N) kap1.

(* calling the stored escape function re-enters the continuation *)
Lemma jump (x : nat) :
evs N (getK N (resume x)) kap0 esc1 = evs N (lk (S x)) kap0 esc1.
Proof.
unfold getK. rewrite evs_get_node.
change (evs N (ofT (toT (abortK N (fonc kap1 (S x))))) kap0 esc1 =
  evs N (lk (S x)) kap0 esc1).
rewrite gas_of_tree. unfold evs, abortK, CallccKGen.abortK.
rewrite ev_abort_node.
reflexivity.
Qed.

Lemma lk_step (x : nat) :
x < n ->
evs N (lk x) kap0 esc1 = print N x (evs N (lk (S x)) kap0 esc1).
Proof.
intro H. unfold lk at 1. rewrite evs_print.
apply Nat.ltb_lt in H. rewrite H. now rewrite jump.
Qed.

Lemma lk_end : evs N (lk n) kap0 esc1 = print N n (pure OutSig N n).
Proof.
unfold lk. rewrite evs_print. rewrite Nat.ltb_irrefl.
unfold evs. rewrite ev_pure. reflexivity.
Qed.

(* the output that prints x, x + 1, ..., x + k - 1, then o *)
Fixpoint pouts (k x : nat) (o : OUT) : OUT :=
match k with 0 => o | S k' => print N x (pouts k' (S x) o) end.

(* the same, as a program *)
Fixpoint pks (k x : nat) (m : PR) : PR :=
match k with 0 => m | S k' => printK N x (pks k' (S x) m) end.

(* from x, the rounds up to n *)
Lemma lk_rounds (k x : nat) :
x + k = n -> evs N (lk x) kap0 esc1 = pouts k x (print N n (pure OutSig N n)).
Proof.
revert x. induction k as [|k IH]; intros x Hx.
- rewrite Nat.add_0_r in Hx. subst x. exact lk_end.
- rewrite (lk_step x) by lia. cbn [pouts]. f_equal. apply IH. lia.
Qed.

(* the program prints 0, 1, ..., n and returns n, from every store *)
Theorem loop_prog_out (s : CONT N TT) :
evs N loop_prog kap0 s = pouts n 0 (print N n (pure OutSig N n)).
Proof.
unfold evs, loop_prog. rewrite ev_callcc.
change (evs N (putK N esc1 (pure ST N 0)) kap1 s =
  pouts n 0 (print N n (pure OutSig N n))).
unfold putK. rewrite evs_put_node.
change (evs N (pure ST N 0) kap1 esc1 =
  pouts n 0 (print N n (pure OutSig N n))).
unfold evs. rewrite ev_pure.
change (evs N (lk 0) kap0 esc1 = pouts n 0 (print N n (pure OutSig N n))).
apply lk_rounds. reflexivity.
Qed.

(* x <- callcc (fun k => put (abort o k); return y); print x; ... *)
Definition loopB (y : nat) : PR := callccK N (putB N y) lkC.

Lemma loop_prog_B : loop_prog = loopB 0.
Proof.
unfold loop_prog, loopB. f_equal. apply CONT_equal. reflexivity.
Qed.

Lemma fbind_pks (k x : nat) (m : PR) (g : CONT N PR) :
fbind (pks k x m) g = pks k x (fbind m g).
Proof.
revert x. induction k as [|k IH]; intro x; cbn [pks].
- reflexivity.
- rewrite fbind_printK, IH. reflexivity.
Qed.

Lemma lk_putRet (f : CONT N TT) :
fonc (kcomp N lkC (putRet N f)) n = printK N n (putK N f (pure ST N n)).
Proof.
change (fbind (lk n) (putRet N f) = printK N n (putK N f (pure ST N n))).
unfold lk. rewrite Nat.ltb_irrefl. rewrite fbind_printK, fbind_pure.
reflexivity.
Qed.

(* kap0 ignores the store *)
Lemma evk_putRet_kap0 (f : CONT N TT) : evk N (putRet N f) kap0 = kap0.
Proof.
apply CONT_equal. extensionality v.
change (@eq (CONT ED OUT) (ev N (putK N f (pure ST N v)) kap0)
  (cstC ED OUT (pure OutSig N v))).
apply CONT_equal. extensionality s.
change (evs N (putK N f (pure ST N v)) kap0 s = pure OutSig N v).
unfold putK. rewrite evs_put_node.
change (evs N (pure ST N v) kap0 f = pure OutSig N v).
unfold evs. rewrite ev_pure. reflexivity.
Qed.

Lemma evs_pks (k x : nat) (m : PR) (s : CONT N TT) :
evs N (pks k x m) kap0 s = pouts k x (evs N m kap0 s).
Proof.
revert x. induction k as [|k IH]; intro x; cbn [pks pouts].
- reflexivity.
- rewrite evs_print, IH. reflexivity.
Qed.

End Loop.
