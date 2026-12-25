From Stdlib Require Import FunctionalExtensionality.
From Domain Require Export EqOrder.
From HO Require Export DStateWp Cong ITMonad.

Unset Implicit Arguments.

(* weakest preconditions for the trees, states in a domain *)
Section DITWp.

Variable V : CPO.
Variable St : DCPO.
Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).

(* the meaning of each operation *)
Variable op : forall a, CONT (L a) (DSN V St (B a)).

Local Coercion cont_fun : CONT >-> Funclass.
Local Abbreviation T := (ITM A SL SB).
Local Abbreviation SM := (DSN V St).
Local Abbreviation DS := (DSt St).
Local Abbreviation U := HO.TreeLib.U.
Local Abbreviation B2 := HO.TreeLib.B2.

Definition dobsm : MONAD_MORPHISM T SM := interp_mor A SL SB SM op.

Definition dobs (D : DCPO) (m : T D) : SM D := dobsm D m.

(* weakest precondition of a continuous postcondition *)
Definition dowp (D : DCPO) (m : T D) (Q : CONT (DS D) V) (s : St) : V :=
dstate_wp V St D (dobs D m) Q s.

Lemma dobs_bot (D : DCPO) : dobs D bot = bot.
Proof.
exact (@mmor_strict _ _ dobsm D).
Qed.

Lemma dobs_ret (D : DCPO) (x : D) :
dobs D (ret_tree A SL SB D x) = ret SM D x.
Proof.
exact (@mmor_ret _ _ dobsm D x).
Qed.

Lemma dobs_trigger (a : A) (u : L a) :
dobs (B a) (trigger A SL SB a u) = fonc (op a) u.
Proof.
exact (interp_mor_trigger A SL SB SM op a u).
Qed.

Definition dobs_k (D E : DCPO) (k : CONT D (T E)) : CONT D (SM E) :=
@Build_CONT D (SM E) (fun x => dobs E (fonc k x))
  (comp_is_continuous (dobsm E) (fonc k)
     (@mmor_continuous _ _ dobsm E) (cont k)).

Lemma dobs_bind (D E : DCPO) (m : T D) (k : CONT D (T E)) :
dobs E (bindC A SL SB D E k m) = bind SM D E (dobs D m) (dobs_k D E k).
Proof.
exact (@mmor_bind _ _ dobsm D E m k).
Qed.

(* an operation node with a continuation on the responses *)
Lemma dobs_vis (D : DCPO) (a : A) (u : L a) (k : CONT (B a) (T D)) :
dobs D (vis A SL SB D a u (sgextC A B (IT A SL SB D) a k)) =
bind SM (B a) D (fonc (op a) u) (dobs_k (B a) D k).
Proof.
unfold dobs, dobsm. cbn [mmor interp_mor].
change (cont_fun (interp A SL SB SM op D)
  (vis A SL SB D a u (sgextC A B (IT A SL SB D) a k)) =
  bind SM (B a) D (fonc (op a) u) (dobs_k (B a) D k)).
unfold interp. rewrite foldA_vis.
f_equal. apply CONT_equal. extensionality b.
change (cont_fun (foldA A SL SB SM op D D (retM SM D))
  (sgext A (fun a => B a) (IT A SL SB D) a (fonc k)
     (sg A (fun a => B a) a b)) =
  dobs D (fonc k b)).
rewrite sgext_at. reflexivity.
Qed.

Lemma dowp_bot (D : DCPO) (Q : CONT (DS D) V) (s : St) :
dowp D bot Q s = bot.
Proof.
unfold dowp. rewrite dobs_bot. reflexivity.
Qed.

Lemma dowp_ret (D : DCPO) (x : D) (Q : CONT (DS D) V) (s : St) :
dowp D (ret_tree A SL SB D x) Q s = fonc Q (x, s).
Proof.
unfold dowp. rewrite dobs_ret. reflexivity.
Qed.

Lemma dowp_trigger (a : A) (u : L a) (Q : CONT (DS (B a)) V) (s : St) :
dowp (B a) (trigger A SL SB a u) Q s =
dstate_wp V St (B a) (fonc (op a) u) Q s.
Proof.
unfold dowp. rewrite dobs_trigger. reflexivity.
Qed.

(* the postcondition (x, s) => dowp (k x) Q s *)
Definition dbind_post (D E : DCPO) (k : CONT D (T E))
(Q : CONT (DS E) V) : CONT (DS D) V :=
dstate_post V St D E (dobs_k D E k) Q.

Lemma dbind_post_apply (D E : DCPO) (k : CONT D (T E))
(Q : CONT (DS E) V) (x : D) (s : St) :
fonc (dbind_post D E k Q) (x, s) = dowp E (fonc k x) Q s.
Proof.
reflexivity.
Qed.

Lemma dowp_bind (D E : DCPO) (m : T D) (k : CONT D (T E))
(Q : CONT (DS E) V) (s : St) :
dowp E (bindC A SL SB D E k m) Q s = dowp D m (dbind_post D E k Q) s.
Proof.
unfold dowp. rewrite dobs_bind. reflexivity.
Qed.

Lemma dowp_vis (D : DCPO) (a : A) (u : L a) (k : CONT (B a) (T D))
(Q : CONT (DS D) V) (s : St) :
dowp D (vis A SL SB D a u (sgextC A B (IT A SL SB D) a k)) Q s =
dstate_wp V St (B a) (fonc (op a) u) (dbind_post (B a) D k Q) s.
Proof.
unfold dowp. rewrite dobs_vis. reflexivity.
Qed.

Lemma dowp_monotone (D : DCPO) (m : T D) (Q Q' : CONT (DS D) V) (s : St) :
(forall p, fonc Q p <= fonc Q' p) -> dowp D m Q s <= dowp D m Q' s.
Proof.
intro HQ. exact (dstate_wp_monotone V St D (dobs D m) Q Q' s HQ).
Qed.

Lemma dowp_continuous (D : DCPO) (Q : CONT (DS D) V) (s : St) :
is_continuous (P1 := T D) (P2 := V) (fun m => dowp D m Q s).
Proof.
apply (comp_is_continuous
  (P1 := T D) (P2 := N V (DS D)) (P3 := V)
  (fun c : CONT (QD V (DS D)) V => fonc c Q)
  (fun m => fonc (dobs D m : CONT St (N V (DS D))) s)).
- exact (@eval_is_continuous_snd (QD V (DS D)) V Q).
- apply (comp_is_continuous
    (P1 := T D) (P2 := SM D) (P3 := N V (DS D))
    (fun st : CONT St (N V (DS D)) => eval (st, s)) (dobs D)).
  + exact (@eval_is_continuous_snd St (N V (DS D)) s).
  + exact (@mmor_continuous _ _ dobsm D).
Qed.

(* congruent programs, for equations satisfied by the observation *)
(* an operation node with any continuation on the positions *)
Lemma dowp_vis_pos (D : DCPO) (a : A) (u : L a) (k : CONT (Pos A B) (T D))
(Q : CONT (DS D) V) (s : St) :
dowp D (vis A SL SB D a u k) Q s =
dstate_wp V St (B a) (fonc (op a) u)
  (dbind_post (B a) D (ccomp k (sgC A B a)) Q) s.
Proof.
assert (E : dobs D (vis A SL SB D a u k) =
  bind SM (B a) D (fonc (op a) u) (dobs_k (B a) D (ccomp k (sgC A B a)))).
{ unfold dobs, dobsm. cbn [mmor interp_mor].
  change (cont_fun (interp A SL SB SM op D) (vis A SL SB D a u k) =
    bind SM (B a) D (fonc (op a) u)
      (dobs_k (B a) D (ccomp k (sgC A B a)))).
  unfold interp. rewrite foldA_vis.
  f_equal. apply CONT_equal. reflexivity. }
unfold dowp. rewrite E. reflexivity.
Qed.

(* the weakest precondition is continuous in the state *)
Lemma dowp_continuous_state (D : DCPO) (m : T D) (Q : CONT (DS D) V) :
is_continuous (P1 := St) (P2 := V) (fun s => dowp D m Q s).
Proof.
exact (comp_is_continuous
  (P1 := St) (P2 := N V (DS D)) (P3 := V)
  (fun c : CONT (QD V (DS D)) V => fonc c Q)
  (fonc (dobs D m : CONT St (N V (DS D))))
  (@eval_is_continuous_snd (QD V (DS D)) V Q)
  (cont (dobs D m : CONT St (N V (DS D))))).
Qed.

(* the weakest precondition is continuous in the postcondition *)
Lemma dowp_continuous_post (D : DCPO) (m : T D) (s : St) :
is_continuous (P1 := CONT_DCPO (DS D) V) (P2 := V) (fun Q => dowp D m Q s).
Proof.
exact (cont (fonc (dobs D m : CONT St (N V (DS D))) s
  : CONT (QD V (DS D)) V)).
Qed.

Section DEquivalence.

Variable R : forall D : DCPO, T D -> T D -> Prop.
Hypothesis R_sound : forall D m1 m2, R D m1 m2 -> dobs D m1 = dobs D m2.

Lemma dobs_cong (D : DCPO) (m1 m2 : T D) :
@mcong T R D m1 m2 -> dobs D m1 = dobs D m2.
Proof.
exact (@cong_sound T R SM dobsm R_sound D m1 m2).
Qed.

Theorem dowp_cong (D : DCPO) (m1 m2 : T D) (Q : CONT (DS D) V) (s : St) :
@mcong T R D m1 m2 -> dowp D m1 Q s = dowp D m2 Q s.
Proof.
intro Heq. unfold dowp. now rewrite (dobs_cong D m1 m2 Heq).
Qed.

End DEquivalence.

End DITWp.
