From Stdlib Require Import FunctionalExtensionality.
From HO Require Export Sets Cases DomainFunctor ITCoprod DState.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* the two operations on a state *)
Inductive sname : Type := Get | Put.

(* State over a parameter: the construction S gives the states *)
Definition stGL (S : ADM) (a : sname) : ADM :=
match a with Get => const_adm U | Put => S end.

Definition stGB (S : ADM) (a : sname) : ADM :=
match a with Get => S | Put => const_adm U end.

(* the State signature at the domain X: the states are ob S X *)
Definition state_sig (S : ADM) (X : CPO) : SIG :=
{| sA := sname;
   sL := fun a => ob (stGL S a) X;
   sB := fun a => ob (stGB S a) X |}.

(* a fixed domain of states: the constant construction *)
Definition state_effect (St : DCPO) : SIG := state_sig (const_adm St) UP.

(* f x x, for a continuous function f of two arguments *)
Lemma diag_continuous (A Y : DCPO) (f : CONT A (CONT_DCPO A Y)) :
is_continuous (P1 := A) (P2 := Y) (fun x => fonc (fonc f x) x).
Proof.
apply (comp_is_continuous (P1 := A) (P2 := PROD_DCPO (CONT_DCPO A Y) A)
  (P3 := Y) eval (fun x => (fonc f x, x))
  (eval_is_continuous (A := A) (B := Y))).
apply (pairing_is_continuous A (CONT_DCPO A Y) A);
  [exact (cont f) | exact (id_is_continuous (P := A))].
Qed.

Definition diagC (A Y : DCPO) (f : CONT A (CONT_DCPO A Y)) : CONT A Y :=
@Build_CONT A Y (fun x => fonc (fonc f x) x) (diag_continuous A Y f).

(* x => bind m (f x), for a continuous f *)
Definition bindFC (T : MONAD) (A D : DCPO) (m : T A)
(f : CONT A (CONT_DCPO A (T D))) : CONT A (T D) :=
@Build_CONT A (T D) (fun x => bind T A D m (fonc f x))
  (comp_is_continuous (P1 := A) (P2 := CONT_DCPO A (T D)) (P3 := T D)
     (fun k => bind T A D m k) (fonc f)
     (bind_continuous_snd T A D m) (cont f)).

Section State.

Variable S : ADM.
Variable X : CPO.

Local Abbreviation St := (ob S X).
Local Abbreviation F := (state_sig S X).

(* reading and writing the state *)
Definition fget : itree F St := trig F Get tt.

Definition fput (s : St) : itree F U := trig F Put s.

Lemma fput_continuous : is_continuous (P1 := St) (P2 := itree F U) fput.
Proof.
replace fput with (fun s : St => impureC F U Put s (fret F U)).
- exact (impureC_continuous_u F U Put (fret F U)).
- extensionality s. unfold fput.
  rewrite impureC_fbind. apply fbind_fret_right.
Qed.

Definition fputC : CONT St (itree F U) :=
@Build_CONT St (itree F U) fput fput_continuous.

(* the five equations of State *)
Inductive state_eqn : forall D : DCPO, itree F D -> itree F D -> Prop :=
| fput_fput : forall s s' : St,
  state_eqn U (sbind (fput s) (fun _ => fput s')) (fput s')
| fput_fget : forall s : St,
  state_eqn St (sbind (fput s) (fun _ => fget))
    (sbind (fput s) (fun _ => pure F St s))
| fget_fput : state_eqn U (fbind fget fputC) (pure F U tt)
| fget_fget : forall (D : DCPO) (f : CONT St (CONT_DCPO St (itree F D))),
  state_eqn D (fbind fget (bindFC (itree_monad F) St D fget f))
    (fbind fget (diagC St (itree F D) f))
| fput_fbot : forall (D : DCPO) (s : St),
  state_eqn D (sbind (fput s) (fun _ => fbot F D)) (fbot F D).

(* an interpretation satisfies the equations if its generic effects do *)
Section Sound.

Variable T : MONAD.
Variable h : forall a : sname, CONT (sL F a) (T (sB F a)).

Local Abbreviation th := (interp_mor sname (sL F) (sB F) T h).
Local Abbreviation gE := (fonc (h Get) tt : T St).
Local Abbreviation pE := (fonc (h Put) : St -> T U).

Hypothesis law_put_put : forall s s' : St,
  bind T U U (pE s) (of_set (T U) (fun _ : unit => pE s')) = pE s'.
Hypothesis law_put_get : forall s : St,
  bind T U St (pE s) (of_set (T St) (fun _ : unit => gE)) =
  bind T U St (pE s) (of_set (T St) (fun _ : unit => ret T St s)).
Hypothesis law_get_put : bind T St U gE (h Put) = ret T U tt.
Hypothesis law_get_get : forall (D : DCPO) (f : CONT St (CONT_DCPO St (T D))),
  bind T St D gE (bindFC T St D gE f) = bind T St D gE (diagC St (T D) f).
Hypothesis law_put_bot : forall (D : DCPO) (s : St),
  bind T U D (pE s) (of_set (T D) (fun _ : unit => bot)) = bot.

Local Abbreviation thC := (fun D : DCPO =>
  @Build_CONT (itree F D) (T D) (th D) (@mmor_continuous _ _ th D)).

Lemma th_trig (a : sname) (u : sL F a) : th (sB F a) (trig F a u) = fonc (h a) u.
Proof.
exact (interp_mor_trigger sname (sL F) (sB F) T h a u).
Qed.

Lemma th_fget : th St fget = gE.
Proof.
exact (th_trig Get tt).
Qed.

Lemma th_fput (s : St) : th U (fput s) = pE s.
Proof.
exact (th_trig Put s).
Qed.

Lemma th_fput' (s : St) : th (discrete_DCPO unit) (fput s) = pE s.
Proof.
exact (th_trig Put s).
Qed.

Lemma th_pure (D : DCPO) (x : D) : th D (pure F D x) = ret T D x.
Proof.
exact (@mmor_ret _ _ th D x).
Qed.

Lemma th_bot (D : DCPO) : th D (fbot F D) = bot.
Proof.
exact (@mmor_strict _ _ th D).
Qed.

Lemma th_sbind (Y : Type) (D : DCPO) (m : itree F (discrete_DCPO Y))
(k : Y -> itree F D) :
th D (sbind m k) =
bind T (discrete_DCPO Y) D (th (discrete_DCPO Y) m)
  (of_set (T D) (fun y => th D (k y))).
Proof.
unfold sbind, fbind.
etransitivity; [exact (@mmor_bind _ _ th (discrete_DCPO Y) D m
  (of_set (itree F D) k)) | ].
f_equal. all: try (now apply CONT_equal).
Qed.

Lemma th_fbind (A D : DCPO) (m : itree F A) (k : CONT A (itree F D)) :
th D (fbind m k) = bind T A D (th A m) (ccomp (thC D) k).
Proof.
unfold fbind.
etransitivity; [exact (@mmor_bind _ _ th A D m k) | ].
f_equal. all: try (now apply CONT_equal).
Qed.

(* the function x => (y => th (f x y)) *)
Lemma thf_continuous (D : DCPO) (f : CONT St (CONT_DCPO St (itree F D))) :
is_continuous (P1 := St) (P2 := CONT_DCPO St (T D))
  (fun x => ccomp (thC D) (fonc f x)).
Proof.
apply (fonc_enough_for_cont (A := St) (B := St) (C := T D)).
apply (exp_is_continuous (P := St) (A := St) (B := T D)).
intro y.
exact (comp_is_continuous (P1 := St) (P2 := itree F D) (P3 := T D)
  (th D) (fun x => fonc (fonc f x) y) (@mmor_continuous _ _ th D)
  (comp_is_continuous (P1 := St) (P2 := CONT_DCPO St (itree F D))
     (P3 := itree F D) (fun c => fonc c y) (fonc f)
     (eval_at_continuous St (itree F D) y) (cont f))).
Qed.

Definition thf (D : DCPO) (f : CONT St (CONT_DCPO St (itree F D))) :
CONT St (CONT_DCPO St (T D)) :=
@Build_CONT St (CONT_DCPO St (T D)) (fun x => ccomp (thC D) (fonc f x))
  (thf_continuous D f).

Lemma state_eqn_sound (D : DCPO) (m1 m2 : itree F D) :
state_eqn D m1 m2 -> th D m1 = th D m2.
Proof.
intro H. destruct H as [s s' | s | | D f | D s].
- rewrite th_sbind. cbv beta.
  rewrite (th_fput' s), (th_fput s').
  exact (law_put_put s s').
- rewrite !th_sbind. cbv beta.
  rewrite (th_fput' s), th_fget, th_pure.
  exact (law_put_get s).
- rewrite th_fbind, th_fget, th_pure.
  rewrite <- law_get_put. f_equal.
  apply CONT_equal. extensionality x. exact (th_fput x).
- rewrite !th_fbind, th_fget.
  transitivity (bind T St D gE (bindFC T St D gE (thf D f))).
  + f_equal. apply CONT_equal. extensionality x.
    change (th D (fbind fget (fonc f x)) =
      bind T St D gE (ccomp (thC D) (fonc f x))).
    rewrite th_fbind, th_fget. reflexivity.
  + rewrite law_get_get. f_equal. apply CONT_equal.
    extensionality x. reflexivity.
- rewrite th_sbind. cbv beta.
  rewrite (th_fput' s), !th_bot.
  exact (law_put_bot D s).
Qed.

(* congruent trees have the same interpretation *)
Theorem state_cong_sound (D : DCPO) (m1 m2 : itree F D) :
@mcong (itree_monad F) state_eqn D m1 m2 -> th D m1 = th D m2.
Proof.
exact (@cong_sound (itree_monad F) state_eqn T th state_eqn_sound D m1 m2).
Qed.

End Sound.

(* the interpretation in the state transformer over any monad *)
Section Transformer.

Variable M : MONAD.

Local Abbreviation SM := (DSM M St).
Local Abbreviation DS := (fun D : DCPO => PROD_DCPO D St).

Lemma dput_continuous :
is_continuous (P1 := St) (P2 := SM U) (dput M St).
Proof.
apply (fonc_enough_for_cont (A := St) (B := St) (C := M (DS U))).
apply (exp_is_continuous (P := St) (A := St) (B := M (DS U))).
intro s.
exact (comp_is_continuous (P1 := St) (P2 := DS U) (P3 := M (DS U))
  (ret M (DS U)) (fun p => (tt, p)) (ret_continuous M (DS U))
  (@is_continuous_pair_snd St U tt)).
Qed.

(* Get returns the state, Put replaces it *)
Definition state_hd (a : sname) : CONT (sL F a) (SM (sB F a)) :=
match a as a' return CONT (sL F a') (SM (sB F a')) with
| Get => of_set (SM St) (fun _ : unit => dget M St)
| Put => @Build_CONT St (SM U) (dput M St) dput_continuous
end.

Lemma sm_law_put_put (s s' : St) :
bind SM U U (dput M St s)
  (of_set (SM U) (fun _ : unit => dput M St s')) = dput M St s'.
Proof.
apply CONT_equal. extensionality s0.
change (bind M (DS U) (DS U) (ret M (DS U) (tt, s))
  (unc M St U U (of_set (SM U) (fun _ : unit => dput M St s'))) =
  ret M (DS U) (tt, s')).
rewrite ret_left. reflexivity.
Qed.

Lemma sm_law_put_get (s : St) :
bind SM U St (dput M St s)
  (of_set (SM St) (fun _ : unit => dget M St)) =
bind SM U St (dput M St s)
  (of_set (SM St) (fun _ : unit => ret SM St s)).
Proof.
apply CONT_equal. extensionality s0.
change (bind M (DS U) (DS St) (ret M (DS U) (tt, s))
  (unc M St U St (of_set (SM St) (fun _ : unit => dget M St))) =
  bind M (DS U) (DS St) (ret M (DS U) (tt, s))
  (unc M St U St (of_set (SM St) (fun _ : unit => ret SM St s)))).
rewrite !ret_left. reflexivity.
Qed.

Lemma sm_law_get_put :
bind SM St U (dget M St) (state_hd Put) = ret SM U tt.
Proof.
apply CONT_equal. extensionality s0.
change (bind M (DS St) (DS U) (ret M (DS St) (s0, s0))
  (unc M St St U (state_hd Put)) = ret M (DS U) (tt, s0)).
rewrite ret_left. reflexivity.
Qed.

Lemma sm_law_get_get (D : DCPO) (f : CONT St (CONT_DCPO St (SM D))) :
bind SM St D (dget M St) (bindFC SM St D (dget M St) f) =
bind SM St D (dget M St) (diagC St (SM D) f).
Proof.
apply CONT_equal. extensionality s0.
change (bind M (DS St) (DS D) (ret M (DS St) (s0, s0))
  (unc M St St D (bindFC SM St D (dget M St) f)) =
  bind M (DS St) (DS D) (ret M (DS St) (s0, s0))
  (unc M St St D (diagC St (SM D) f))).
rewrite !ret_left. cbn.
change (bind M (DS St) (DS D) (ret M (DS St) (s0, s0))
  (unc M St St D (fonc f s0)) =
  fonc (fonc (fonc f s0) s0 : CONT St (M (DS D))) s0).
rewrite ret_left. reflexivity.
Qed.

Lemma sm_law_put_bot (D : DCPO) (s : St) :
bind SM U D (dput M St s) (of_set (SM D) (fun _ : unit => bot)) =
bot.
Proof.
apply CONT_equal. extensionality s0.
change (bind M (DS U) (DS D) (ret M (DS U) (tt, s))
  (unc M St U D (of_set (SM D) (fun _ : unit => bot))) =
  fonc (bot : SM D) s0).
rewrite ret_left. reflexivity.
Qed.

Definition state_interp : MONAD_MORPHISM (itree_monad F) SM :=
interp_mor sname (sL F) (sB F) SM state_hd.

(* congruent trees have the same interpretation *)
Theorem state_interp_sound (D : DCPO) (m1 m2 : itree F D) :
@mcong (itree_monad F) state_eqn D m1 m2 ->
state_interp D m1 = state_interp D m2.
Proof.
exact (state_cong_sound SM state_hd sm_law_put_put sm_law_put_get
  sm_law_get_put sm_law_get_get sm_law_put_bot D m1 m2).
Qed.

End Transformer.

End State.

Arguments fget {S X}.
Arguments fput {S X}.
