From Stdlib Require Import FunctionalExtensionality.
From HO Require Export HOCommon DomEqSum DState StateItree.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* a store that holds a program: State whose states are the programs *)
Local Abbreviation stGLp := (stGL par_adm).
Local Abbreviation stGBp := (stGB par_adm).

(* output: Print takes a number *)
Inductive oop : Type := OPrint.

Definition ouGL (a : oop) : ADM := const_adm (discrete_DCPO nat).
Definition ouGB (a : oop) : ADM := const_adm U.

Section Store.

Variable D : DCPO.

(* the sum of the two signatures, and its solution *)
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

(* output trees, and the state transformer over them, the store as state *)
Local Abbreviation MO := (Compat.itree_monad OutSig).
Definition SMO : MONAD := DSM MO TT.
Local Abbreviation DS := (fun X : DCPO => PROD_DCPO X TT).

(* the store: the interpretation of State, Get returns the state, Put replaces it *)
Definition st_hd (a : sname) :
CONT (LT (inl a)) (SMO (BT (inl a))) :=
state_hd par_adm TP MO a.

(* output: Print prints, the state unchanged *)
Lemma printS_cont (n : nat) :
is_continuous (P1 := TT) (P2 := MO (DS U))
  (fun s => print (DS U) n (pure OutSig (DS U) (tt, s))).
Proof.
exact (comp_is_continuous (P1 := TT) (P2 := MO (DS U)) (P3 := MO (DS U))
  (print (DS U) n) (fun s => pure OutSig (DS U) (tt, s))
  (print_continuous (DS U) n)
  (comp_is_continuous (P1 := TT) (P2 := DS U) (P3 := MO (DS U))
     (pure OutSig (DS U)) (fun s => (tt, s)) (pure_is_continuous OutSig (DS U))
     (@is_continuous_pair_snd TT U tt))).
Qed.

Definition printS (n : nat) : SMO U :=
@Build_CONT TT (MO (DS U))
  (fun s => print (DS U) n (pure OutSig (DS U) (tt, s))) (printS_cont n).

Definition ou_hd (a : oop) :
CONT (LT (inr a)) (SMO (BT (inr a))) :=
match a as a' return CONT (LT (inr a')) (SMO (BT (inr a'))) with
| OPrint => @Build_CONT (discrete_DCPO nat) (SMO U) printS
    (@from_discrete_cont nat (SMO U) printS)
end.

(* running a program: the pair of the two interpretations *)
Definition runM : MONAD_MORPHISM (G_monad SA GL GB D) SMO :=
sum_interp sname oop stGLp stGBp ouGL ouGB D SMO st_hd ou_hd.

Definition run (m : PR) (s : TT) : MO (DS D) :=
fonc (runM D m : CONT TT (MO (DS D))) s.

(* programs *)
Definition getK (k : CONT TT PR) : PR := impureC ST D (inl Get) tt k.
Definition putK (p : TT) (m : PR) : PR :=
impureC ST D (inl Put) p (cstC U PR m).
Definition printK (n : nat) (m : PR) : PR :=
impureC ST D (inr OPrint) n (cstC U PR m).

Local Abbreviation hd := (sum_hd sname oop stGLp stGBp ouGL ouGB D SMO st_hd ou_hd).
Local Abbreviation runC := (interp SA LT BT SMO hd D).

(* on an operation node: the operation, then the rest *)
Lemma runM_node (a : SA) (u : LT a) (k : CONT (BT a) PR) :
runM D (impureC ST D a u k) =
bind SMO (BT a) D (fonc (hd a) u) (ccomp runC k).
Proof.
exact (interp_mor_vis SA LT BT SMO hd D a u k).
Qed.

(* the equations of run *)
Lemma run_bot (s : TT) : run (fbot ST D) s = fbot OutSig (DS D).
Proof.
unfold run.
etransitivity; [exact (f_equal (fun c : CONT TT (MO (DS D)) => fonc c s)
  (@mmor_strict _ _ runM D)) | reflexivity].
Qed.

Lemma run_pure (x : D) (s : TT) :
run (pure ST D x) s = pure OutSig (DS D) (x, s).
Proof.
unfold run.
etransitivity; [exact (f_equal (fun c : CONT TT (MO (DS D)) => fonc c s)
  (@mmor_ret _ _ runM D x)) | reflexivity].
Qed.

Lemma run_get (k : CONT TT PR) (s : TT) :
run (getK k) s = run (fonc k s) s.
Proof.
unfold run, getK.
etransitivity; [exact (f_equal (fun c : CONT TT (MO (DS D)) => fonc c s)
  (runM_node (inl Get) tt k)) | ].
cbn [bind SMO DSM dbind fonc sum_hd st_hd state_hd of_set dget].
rewrite (ret_left MO). reflexivity.
Qed.

Lemma run_put (p : TT) (m : PR) (s : TT) :
run (putK p m) s = run m p.
Proof.
unfold run, putK.
etransitivity; [exact (f_equal (fun c : CONT TT (MO (DS D)) => fonc c s)
  (runM_node (inl Put) p (cstC U PR m))) | ].
cbn [bind SMO DSM dbind fonc sum_hd st_hd state_hd dput].
rewrite (ret_left MO). reflexivity.
Qed.


Lemma run_print (n : nat) (m : PR) (s : TT) :
run (printK n m) s = print (DS D) n (run m s).
Proof.
unfold run, printK.
etransitivity; [exact (f_equal (fun c : CONT TT (MO (DS D)) => fonc c s)
  (runM_node (inr OPrint) n (cstC U PR m))) | ].
cbn [bind SMO DSM dbind fonc sum_hd ou_hd printS].
set (K := unc MO TT U D (ccomp runC (cstC U PR m))).
change (@Compat.fbind OutSig (DS U) (DS D)
  (print (DS U) n (pure OutSig (DS U) (tt, s))) K =
  print (DS D) n (fonc (runM D m : CONT TT (MO (DS D))) s)).
unfold print. rewrite Cases.fbind_impureC.
f_equal. apply CONT_equal. extensionality b.
change (@Compat.fbind OutSig (DS U) (DS D) (pure OutSig (DS U) (tt, s)) K =
  fonc (runM D m : CONT TT (MO (DS D))) s).
rewrite Compat.fbind_pure. reflexivity.
Qed.

(* the root and the subtrees of an operation node, in this signature *)
Lemma rootS (a : SA) (u : LT a) (k : CONT (BT a) PR) :
Root SA LT BT D
  (impureC ST D a u k) = lift (lop SA LT D a u).
Proof.
exact (Root_NodeC _ _ _ _ _ _).
Qed.

Lemma kidS (a : SA) (u : LT a) (k : CONT (BT a) PR) (b : BT a) :
Kid SA LT BT D
  (impureC ST D a u k) (pos a b) = fonc k b.
Proof.
exact (Kid_impureC ST D a u k b).
Qed.

(* the program that reads the store and runs what it finds *)
Definition run_stored : PR := getK ofTC.

(* storing q and running the stored program is running q from q *)
Theorem put_run_stored (q s : TT) :
run (putK q run_stored) s = run (ofT q) q.
Proof.
rewrite run_put. unfold run_stored. rewrite run_get. reflexivity.
Qed.

(* Landin's knot: store run_stored, then run it *)
Definition loop : TT := toT run_stored.
Definition knot : PR := putK loop run_stored.

Lemma as_tree_loop : fonc ofTC loop = run_stored.
Proof.
exact (gas_of_tree SA GL GB D run_stored).
Qed.

Local Abbreviation SMD := (functor SMO D).
Local Abbreviation TC := (PR).
Local Abbreviation YC := (SMD).
Local Abbreviation GA := (ga SA LT BT SMO hd D D (retM SMO D)).
Local Abbreviation FS := (fold_step SA LT BT D SMD GA
  (ga_cont_k SA LT BT SMO hd D D (retM SMO D))
  (ga_cont_l SA LT BT SMO hd D D (retM SMO D))).

Local Abbreviation evalL := (fun phi : CONT PR SMD =>
  fonc (fonc phi run_stored : CONT TT (MO (DS D))) loop).

(* one step of run keeps the knot undefined *)
Lemma knot_step (it : CONT PR SMD) :
evalL it = fbot OutSig (DS D) -> evalL (FS it) = fbot OutSig (DS D).
Proof.
intro IH.
change (fonc (step_fun SA LT BT D SMD GA it run_stored : CONT TT (MO (DS D))) loop =
  fbot OutSig (DS D)).
unfold step_fun, gs. cbn [fst snd].
unfold run_stored, getK.
rewrite rootS.
change (bind MO (DS TT) (DS D) (ret MO (DS TT) (loop, loop))
  (unc MO TT TT D
     (ccomp
        (kids SA LT BT D SMD it (impureC ST D (inl Get) tt ofTC))
        (sgC SA BT (inl Get)))) = fbot OutSig (DS D)).
rewrite (ret_left MO).
change (fonc (fonc it
  (Kid SA LT BT D
     (impureC ST D (inl Get) tt ofTC) (pos (inl Get) loop))
  : CONT TT (MO (DS D))) loop = fbot OutSig (DS D)).
rewrite (kidS (inl Get) tt ofTC loop).
rewrite as_tree_loop. exact IH.
Qed.

Theorem run_loop : run run_stored loop = fbot OutSig (DS D).
Proof.
assert (HF : is_continuous (P1 := CONT_DCPO PR SMD) (P2 := MO (DS D))
  (fun phi : CONT PR SMD => evalL phi)).
{ exact (comp_is_continuous (P1 := CONT_DCPO PR SMD)
    (P2 := CONT_DCPO TT (MO (DS D))) (P3 := MO (DS D))
    (fun y : CONT TT (MO (DS D)) => fonc y loop)
    (fun phi : CONT PR SMD => fonc phi run_stored)
    (eval_at_continuous TT (MO (DS D)) loop)
    (eval_at_continuous PR SMD run_stored)). }
change (evalL (ffix (X := CONT_CPO TC YC) FS) = fbot OutSig (DS D)).
apply (ffix_ind (X := CONT_CPO TC YC) FS
  (fun phi : CONT PR SMD => evalL phi = fbot OutSig (DS D))).
- apply continuous_implies_monotonic. apply fold_step_continuous.
- exact (admissible_eq_bot (X := CONT_DCPO PR SMD)
    (Y := (MO (DS D))) _ HF).
- reflexivity.
- exact knot_step.
Qed.

(* the order of T is not equality *)
Lemma T_not_eq_order : ~ eq_order TT.
Proof.
intro H.
assert (Hle : ord (p := TT) (toT (fbot ST D)) loop).
{ exact (continuous_implies_monotonic (fonc toTC) (cont toTC) _ _
    (bot_least (c := PR) run_stored)). }
assert (E := H _ _ Hle).
apply (f_equal ofT) in E.
unfold loop in E. rewrite !gas_of_tree in E.
unfold run_stored, getK in E.
exact (impureC_not_fbot ST D (inl Get) tt _ (eq_sym E)).
Qed.

(* the knot is undefined, from every store *)
Theorem knot_undefined (s : TT) : run knot s = fbot OutSig (DS D).
Proof.
unfold knot. rewrite run_put. exact run_loop.
Qed.

End Store.
