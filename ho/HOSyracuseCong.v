(* Syracuse through Landin's knot is congruent to a recursive loop. *)
From Stdlib Require Import FunctionalExtensionality PropExtensionality Arith Lia.
From HO Require Export HOSyracuse.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.
Local Transparent IT ret_tree.

(* the copy step on the trees over a signature *)
Section CopyStep.

Variable F : SIG.
Variable D : DCPO.

Local Abbreviation A := (sA F).
Local Abbreviation cL := (fun a : A => const_adm (sL F a)).
Local Abbreviation cB := (fun a : A => const_adm (sB F a)).
Local Abbreviation PR := (itree F D).
Local Abbreviation CT := (CONT_CPO PR PR).

Definition cstep : CT -> CT :=
fstep A cL cB D PR (tretC A cL cB D) (tnodeC A cL cB D).

Lemma cstep_continuous : is_continuous (P1 := CT) (P2 := CT) cstep.
Proof.
exact (fstep_continuous A cL cB D PR (tretC A cL cB D) (tnodeC A cL cB D)).
Qed.

Lemma cstep_pure (psi : CT) (x : D) : fonc (cstep psi) (pure F D x) = pure F D x.
Proof.
exact (ps_ret A cL cB D psi x).
Qed.

Lemma impureC_tnode (a : A) (u : sL F a) (k : CONT (sB F a) PR) :
impureC F D a u k = tnode A cL cB D a u k.
Proof.
unfold impureC, vis, NodeC, Node, lop, sg. cbv beta iota.
f_equal. apply CONT_equal. extensionality b.
exact (sgext_at A (fun a => sB F a) PR a (fonc k) b).
Qed.

Lemma cstep_node (psi : CT) (a : A) (u : sL F a) (k : CONT (sB F a) PR) :
fonc (cstep psi) (impureC F D a u k) = impureC F D a u (ccomp psi k).
Proof.
rewrite !impureC_tnode. exact (ps_node A cL cB D psi a u k).
Qed.

(* the identity is the least fixed point of the copy step *)
Lemma cstep_fix (t : PR) : fonc (ffix (X := CT) cstep) t = t.
Proof.
exact (copy_id A cL cB D t).
Qed.

End CopyStep.

Section SyracuseCong.

Local Abbreviation SN := (prod_adm par_adm (const_adm (discrete_DCPO nat))).
Local Abbreviation stGLs := (stGL SN).
Local Abbreviation stGBs := (stGB SN).
Local Abbreviation SA := (sname + oop)%type.
Local Abbreviation GL := (GL12 sname oop stGLs ouGL).
Local Abbreviation GB := (GB12 sname oop stGBs ouGB).
Local Abbreviation TP := (T12 sname oop stGLs stGBs ouGL ouGB U).
Local Abbreviation TT := (@dcpo_cpo TP).
Local Abbreviation St := (ob SN TP).
Local Abbreviation ST := (GSigT SA GL GB U).
Local Abbreviation PR := (Compat.itree ST U).
Local Abbreviation LS := (GSL SA GL TP).
Local Abbreviation BS := (GSB SA GB TP).
Local Abbreviation ofT := (gas_tree SA GL GB U).
Local Abbreviation ofTC := (gunfoldTC SA GL GB U).
Local Abbreviation TM := (itree_monad ST).
Local Abbreviation CT := (CONT_CPO PR PR).
Local Abbreviation NP := (EXP_CPO nat PR).
Local Abbreviation cs := (cstep ST U).

(* the operations, as trees *)
Definition tget : itree ST St := trig ST (inl Get) tt.
Definition tput (s : St) : itree ST U := trig ST (inl Put) s.
Definition tprint (n : nat) : itree ST U := trig ST (inr OPrint) n.

(* three equations of State, and a put commutes with a print *)
Inductive sy_eqn : forall D : DCPO, itree ST D -> itree ST D -> Prop :=
| sy_put_get : forall s : St,
  sy_eqn St (fbind (tput s) (cstC U (itree ST St) tget))
    (fbind (tput s) (cstC U (itree ST St) (pure ST St s)))
| sy_put_put : forall s s' : St,
  sy_eqn U (fbind (tput s) (cstC U (itree ST U) (tput s'))) (tput s')
| sy_put_bot : forall (D : DCPO) (s : St),
  sy_eqn D (fbind (tput s) (cstC U (itree ST D) (fbot ST D))) (fbot ST D)
| sy_put_print : forall (s : St) (n : nat),
  sy_eqn U (fbind (tput s) (cstC U (itree ST U) (tprint n)))
    (fbind (tprint n) (cstC U (itree ST U) (tput s))).

Local Abbreviation cg := (@mcong TM sy_eqn).

Lemma cg_fbind (D E : DCPO) (m1 m2 : itree ST D) (f1 f2 : CONT D (itree ST E)) :
cg D m1 m2 -> (forall x, cg E (fonc f1 x) (fonc f2 x)) ->
cg E (fbind m1 f1) (fbind m2 f2).
Proof.
intros H1 H2. exact (@cong_bind TM sy_eqn D E m1 m2 f1 f2 H1 H2).
Qed.

(* a put or a print, then a bind *)
Lemma put_tr (s : St) (m : PR) : kput s m = fbind (tput s) (cstC U PR m).
Proof.
exact (impureC_fbind ST U (inl Put) s (cstC U PR m)).
Qed.

Lemma print_tr (n : nat) (m : PR) : kprint n m = fbind (tprint n) (cstC U PR m).
Proof.
exact (impureC_fbind ST U (inr OPrint) n (cstC U PR m)).
Qed.

Lemma put_seq (D : DCPO) (s : St) (m : itree ST D) (k : CONT D PR) :
fbind (fbind (tput s) (cstC U (itree ST D) m)) k = kput s (fbind m k).
Proof.
rewrite fbind_assoc, put_tr. f_equal. now apply CONT_equal.
Qed.

Lemma print_seq (D : DCPO) (n : nat) (m : itree ST D) (k : CONT D PR) :
fbind (fbind (tprint n) (cstC U (itree ST D) m)) k = kprint n (fbind m k).
Proof.
rewrite fbind_assoc, print_tr. f_equal. now apply CONT_equal.
Qed.

(* the equations, on trees with continuations *)
Lemma cg_put_get (s : St) (k : CONT St PR) :
cg U (kput s (kget k)) (kput s (fonc k s)).
Proof.
replace (kput s (kget k))
  with (fbind (fbind (tput s) (cstC U (itree ST St) tget)) k).
replace (kput s (fonc k s))
  with (fbind (fbind (tput s) (cstC U (itree ST St) (pure ST St s))) k).
- apply cg_fbind; [apply cong_eqn; constructor | intro; apply cong_refl].
- rewrite put_seq, fbind_pure. reflexivity.
- rewrite put_seq. unfold kget, tget. now rewrite impureC_fbind.
Qed.

Lemma cg_put_put (s s' : St) (m : PR) : cg U (kput s (kput s' m)) (kput s' m).
Proof.
replace (kput s (kput s' m))
  with (fbind (fbind (tput s) (cstC U (itree ST U) (tput s'))) (cstC U PR m)).
- rewrite (put_tr s' m).
  apply cg_fbind; [apply cong_eqn; constructor | intro; apply cong_refl].
- rewrite put_seq, <- put_tr. reflexivity.
Qed.

Lemma cg_put_bot (s : St) : cg U (kput s bot) bot.
Proof.
rewrite put_tr. apply cong_eqn. exact (sy_put_bot U s).
Qed.

Lemma cg_put_print (s : St) (n : nat) (m : PR) :
cg U (kput s (kprint n m)) (kprint n (kput s m)).
Proof.
replace (kput s (kprint n m))
  with (fbind (fbind (tput s) (cstC U (itree ST U) (tprint n))) (cstC U PR m)).
replace (kprint n (kput s m))
  with (fbind (fbind (tprint n) (cstC U (itree ST U) (tput s))) (cstC U PR m)).
- apply cg_fbind; [apply cong_eqn; constructor | intro; apply cong_refl].
- rewrite print_seq, <- put_tr. reflexivity.
- rewrite put_seq, <- print_tr. reflexivity.
Qed.

Lemma cg_print (n : nat) (m m' : PR) : cg U m m' -> cg U (kprint n m) (kprint n m').
Proof.
intro H. rewrite !print_tr.
apply cg_fbind; [apply cong_refl | intro; exact H].
Qed.

(* the copy step on a get, a put and a print *)
Lemma cs_get (psi : CT) (k : CONT St PR) :
fonc (cs psi) (kget k) = kget (ccomp psi k).
Proof.
exact (cstep_node ST U psi (inl Get) tt k).
Qed.

Lemma cs_put (psi : CT) (s : St) (m : PR) :
fonc (cs psi) (kput s m) = kput s (fonc psi m).
Proof.
unfold kput. rewrite cstep_node. f_equal. now apply CONT_equal.
Qed.

Lemma cs_print (psi : CT) (n : nat) (m : PR) :
fonc (cs psi) (kprint n m) = kprint n (fonc psi m).
Proof.
unfold kprint. rewrite cstep_node. f_equal. now apply CONT_equal.
Qed.

(* the knot, the stored tree being run through psi *)
Definition gsrun : CONT St PR := ccomp ofTC fstC.

Definition eknot (psi : CT) (n : nat) : PR :=
kput (sloop, n) (kget (ccomp psi gsrun)).

Lemma eknot_fix (n : nat) : eknot (ffix (X := CT) cs) n = sknot n.
Proof.
unfold eknot, sknot, srun. do 2 f_equal.
apply CONT_equal. extensionality st. exact (cstep_fix ST U _).
Qed.

(* the recursive loop: print n, stop at 1, otherwise go on with the next number *)
Definition lstep (l : NP) : NP := fun n =>
kprint n (if Nat.eqb n 1 then kput (sloop, 1) (pure ST U tt) else l (syr n)).

Definition rloop : NP := ffix (X := NP) lstep.

(* one round of the knot takes four copy steps *)
Lemma eknot_round (k : nat) : forall n,
cg U (eknot (iterate (X := CT) (k * 4) bot cs) n)
  (iterate (X := NP) k bot lstep n).
Proof.
induction k as [|k IH]; intro n.
- eapply cong_trans; [apply cg_put_get | ]. exact (cg_put_bot (sloop, n)).
- change (iterate (X := CT) (S k * 4) bot cs)
    with (cs (cs (cs (cs (iterate (X := CT) (k * 4) bot cs))))).
  change (iterate (X := NP) (S k) bot lstep n)
    with (lstep (iterate (X := NP) k bot lstep) n).
  set (psi := iterate (X := CT) (k * 4) bot cs) in *.
  eapply cong_trans; [apply cg_put_get | ].
  change (fonc (ccomp (cs (cs (cs (cs psi)))) gsrun) (sloop, n))
    with (fonc (cs (cs (cs (cs psi)))) (ofT sloop)).
  unfold sloop at 2. rewrite (gas_of_tree SA GL GB U sbody).
  unfold sbody. rewrite cs_get.
  eapply cong_trans; [apply cg_put_get | ].
  change (fonc (ccomp (cs (cs (cs psi))) sbodyK) (sloop, n))
    with (fonc (cs (cs (cs psi))) (kprint n (scont sloop n))).
  rewrite cs_print.
  eapply cong_trans; [apply cg_put_print | ].
  unfold lstep, scont. apply cg_print.
  destruct (Nat.eqb n 1) eqn:Hn.
  + apply Nat.eqb_eq in Hn. subst n. rewrite !cstep_pure. apply cong_refl.
  + rewrite cs_put. unfold srun. rewrite cs_get.
    eapply cong_trans; [apply cg_put_put | ]. exact (IH (syr n)).
Qed.


Lemma kprint_continuous (n : nat) :
is_continuous (P1 := PR) (P2 := PR) (kprint n).
Proof.
exact (comp_is_continuous (P1 := PR) (P2 := CONT_DCPO U PR) (P3 := PR)
  (impureC ST U (inr OPrint) n) (cstC U PR)
  (impureC_continuous_k ST U (inr OPrint) n) (cstC_continuous U PR)).
Qed.

Lemma lstep_continuous : is_continuous (P1 := NP) (P2 := NP) lstep.
Proof.
apply (exp_is_continuous (P := NP) (A := nat) (B := PR) lstep).
intro n. unfold lstep. destruct (Nat.eqb n 1).
- apply (cst_is_continuous (P1 := NP) (P2 := PR)).
- exact (comp_is_continuous (P1 := NP) (P2 := PR) (P3 := PR)
    (kprint n) (fun l : EXP nat PR => l (syr n))
    (kprint_continuous n) (apply_exp_cont (syr n))).
Qed.

(* the loop satisfies its recursive definition *)
Lemma rloop_eq (n : nat) :
rloop n =
kprint n (if Nat.eqb n 1 then kput (sloop, 1) (pure ST U tt) else rloop (syr n)).
Proof.
change (rloop n = lstep rloop n).
exact (f_equal (fun l : EXP nat PR => l n)
  (eq_sym (ffix_fixpoint_eq (X := NP) lstep lstep_continuous))).
Qed.

Lemma eknot_continuous (n : nat) :
is_continuous (P1 := CONT_DCPO PR PR) (P2 := PR) (fun psi => eknot psi n).
Proof.
exact (comp_is_continuous (P1 := CONT_DCPO PR PR) (P2 := CONT_DCPO St PR)
  (P3 := PR) (fun k => kput (sloop, n) (kget k)) (fun psi => ccomp psi gsrun)
  (comp_is_continuous (P1 := CONT_DCPO St PR) (P2 := PR) (P3 := PR)
     (fun m => kput (sloop, n) m) kget
     (comp_is_continuous (P1 := PR) (P2 := CONT_DCPO U PR) (P3 := PR)
        (impureC ST U (inl Put) (sloop, n)) (cstC U PR)
        (impureC_continuous_k ST U (inl Put) (sloop, n))
        (cstC_continuous U PR))
     (impureC_continuous_k ST U (inl Get) tt))
  (ccomp_continuous_fst St PR PR gsrun)).
Qed.

(* Syracuse through the knot is congruent to the recursive loop *)
Theorem sknot_rloop (n : nat) : cg U (sknot n) (rloop n).
Proof.
assert (Hm1 : is_monotonic (P1 := CT) (P2 := CT) cs)
  by (apply continuous_implies_monotonic, cstep_continuous).
assert (Hm2 : is_monotonic (P1 := NP) (P2 := NP) lstep)
  by (apply continuous_implies_monotonic, lstep_continuous).
assert (Ha : is_above_diag (fun k => k * 4)) by (intro k; lia).
rewrite <- eknot_fix.
rewrite (ffix_subset_enough (X := CT) cs (fun k => k * 4) Hm1 Ha).
unfold ffix_subset, rloop, ffix.
rewrite (lub_or_bot_eq _ (iterate_subset_directed (X := CT) cs _ Hm1 Ha)).
rewrite (lub_or_bot_eq _ (iterate_directed (X := NP) lstep Hm2)).
apply (@cong_lub_cont TM sy_eqn (CONT_DCPO PR PR) (EXP_DCPO nat PR) U
  (fun psi => eknot psi n) (fun l : EXP nat PR => l n)).
- exact (eknot_continuous n).
- exact (apply_exp_cont n).
- intros d1 (k & ->). exists (iterate (X := NP) k bot lstep).
  split; [now exists k | apply eknot_round].
- intros d2 (k & ->). exists (iterate (X := CT) (k * 4) bot cs).
  split; [now exists k | apply cong_sym, eknot_round].
Qed.

(* the equations hold for the interpretation of the logic *)
Local Abbreviation SMS := (DSN LT St).
Local Abbreviation dob := (dobs LT St SA LS BS sy_op).

Lemma dob_seq (D : DCPO) (a : SA) (u : LS a) (m : itree ST D) :
dob D (fbind (trig ST a u) (cstC (BS a) (itree ST D) m)) =
bind SMS (BS a) D (fonc (sy_op a) u) (cstC (BS a) (SMS D) (dob D m)).
Proof.
unfold fbind, trig.
rewrite (dobs_bind LT St SA LS BS sy_op), (dobs_trigger LT St SA LS BS sy_op).
f_equal. now apply CONT_equal.
Qed.

Lemma cst_of_set (Y : CPO) (y : Y) : cstC U Y y = of_set Y (fun _ : unit => y).
Proof.
now apply CONT_equal.
Qed.

Lemma dob_tget : dob St tget = fonc (sdop LT SN TP Get) tt.
Proof.
exact (dobs_trigger LT St SA LS BS sy_op (inl Get) tt).
Qed.

Lemma dob_tput (s : St) : dob U (tput s) = fonc (sdop LT SN TP Put) s.
Proof.
exact (dobs_trigger LT St SA LS BS sy_op (inl Put) s).
Qed.

Lemma dob_tprint (n : nat) : dob U (tprint n) = ret SMS U tt.
Proof.
exact (dobs_trigger LT St SA LS BS sy_op (inr OPrint) n).
Qed.

Lemma dob_put_seq (D : DCPO) (s : St) (m : itree ST D) :
dob D (fbind (tput s) (cstC U (itree ST D) m)) =
bind SMS U D (fonc (sdop LT SN TP Put) s)
  (of_set (SMS D) (fun _ : unit => dob D m)).
Proof.
etransitivity; [exact (dob_seq D (inl Put) s m) | ].
now rewrite cst_of_set.
Qed.

Lemma dob_print_seq (D : DCPO) (n : nat) (m : itree ST D) :
dob D (fbind (tprint n) (cstC U (itree ST D) m)) = dob D m.
Proof.
etransitivity; [exact (dob_seq D (inr OPrint) n m) | ].
change (fonc (sy_op (inr OPrint)) n) with (ret SMS U tt).
now rewrite (ret_left SMS).
Qed.

Lemma sy_eqn_sound (D : DCPO) (m1 m2 : itree ST D) :
sy_eqn D m1 m2 -> dob D m1 = dob D m2.
Proof.
intros [s | s s' | E s | s n].
- rewrite !dob_put_seq, dob_tget.
  unfold pure. rewrite (dobs_ret LT St SA LS BS sy_op).
  exact (sn_law_put_get LT SN TP s).
- rewrite dob_put_seq, !dob_tput. exact (sn_law_put_put LT SN TP s s').
- rewrite dob_put_seq. unfold fbot. rewrite (dobs_bot LT St SA LS BS sy_op).
  exact (sn_law_put_bot LT SN TP E s).
- rewrite dob_put_seq, dob_print_seq, dob_tprint, dob_tput.
  replace (of_set (SMS U) (fun _ : unit => ret SMS U tt)) with (retM SMS U).
  + now rewrite (ret_right SMS).
  + apply CONT_equal. extensionality u. now destruct u.
Qed.

(* the recursive loop, if it terminates, ends with the number 1 *)
Theorem rloop_one (n : nat) (s : St) : swlp (rloop n) Q1 s.
Proof.
unfold swlp.
rewrite <- (dowp_cong LT St SA LS BS sy_op sy_eqn sy_eqn_sound U
  (sknot n) (rloop n) Q1 s (sknot_rloop n)).
exact (syracuse_knot n s).
Qed.

End SyracuseCong.
