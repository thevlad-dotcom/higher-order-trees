From Stdlib Require Import FunctionalExtensionality.
From HO Require Export StateItree DITWp.

Unset Implicit Arguments.

Local Abbreviation U := HO.TreeLib.U.

(* the State instance of the logic, states in a domain *)
Section StateWp.

Variable V : CPO.
Variable S : ADM.
Variable X : CPO.

Local Abbreviation St := (ob S X).
Local Abbreviation F := (state_sig S X).
Local Abbreviation SN := (DSN V St).
Local Abbreviation DS := (DSt St).

(* the generic effects: those of the state transformer over the continuation monad *)
Definition sdop (a : sname) : CONT (sL F a) (DSN V St (sB F a)) :=
state_hd S X (N V) a.

(* weakest precondition of a tree over the State signature *)
Definition swp (D : DCPO) (m : itree F D) (Q : CONT (DS D) V) (s : St) : V :=
dowp V St sname (sLf F) (sBf F) sdop D m Q s.

Lemma swp_bot (D : DCPO) (Q : CONT (DS D) V) (s : St) :
swp D (fbot F D) Q s = bot.
Proof.
exact (dowp_bot V St sname (sLf F) (sBf F) sdop D Q s).
Qed.

Lemma swp_pure (D : DCPO) (x : D) (Q : CONT (DS D) V) (s : St) :
swp D (pure F D x) Q s = fonc Q (x, s).
Proof.
exact (dowp_ret V St sname (sLf F) (sBf F) sdop D x Q s).
Qed.

Lemma swp_fget (Q : CONT (DS St) V) (s : St) :
swp St fget Q s = fonc Q (s, s).
Proof.
exact (dowp_trigger V St sname (sLf F) (sBf F) sdop Get tt Q s).
Qed.

Lemma swp_fput (s' : St) (Q : CONT (DS U) V) (s : St) :
swp U (fput s') Q s = fonc Q (tt, s').
Proof.
exact (dowp_trigger V St sname (sLf F) (sBf F) sdop Put s' Q s).
Qed.

Lemma swp_fbind (D E : DCPO) (m : itree F D) (k : CONT D (itree F E))
(Q : CONT (DS E) V) (s : St) :
swp E (fbind m k) Q s =
swp D m (dbind_post V St sname (sLf F) (sBf F) sdop D E k Q) s.
Proof.
exact (dowp_bind V St sname (sLf F) (sBf F) sdop D E m k Q s).
Qed.

Lemma swp_monotone (D : DCPO) (m : itree F D) (Q Q' : CONT (DS D) V) (s : St) :
(forall p, fonc Q p <= fonc Q' p) -> swp D m Q s <= swp D m Q' s.
Proof.
exact (dowp_monotone V St sname (sLf F) (sBf F) sdop D m Q Q' s).
Qed.

Lemma swp_continuous (D : DCPO) (Q : CONT (DS D) V) (s : St) :
is_continuous (P1 := itree F D) (P2 := V) (fun m => swp D m Q s).
Proof.
exact (dowp_continuous V St sname (sLf F) (sBf F) sdop D Q s).
Qed.

(* the laws of the generic effects, from those of the state transformer *)
Lemma sn_law_put_put (s s' : St) :
bind SN U U (fonc (sdop Put) s)
  (of_set (SN U) (fun _ : unit => fonc (sdop Put) s')) =
fonc (sdop Put) s'.
Proof.
exact (sm_law_put_put S X (N V) s s').
Qed.

Lemma sn_law_put_get (s : St) :
bind SN U St (fonc (sdop Put) s)
  (of_set (SN St) (fun _ : unit => fonc (sdop Get) tt)) =
bind SN U St (fonc (sdop Put) s)
  (of_set (SN St) (fun _ : unit => ret SN St s)).
Proof.
exact (sm_law_put_get S X (N V) s).
Qed.

Lemma sn_law_get_put :
bind SN St U (fonc (sdop Get) tt) (sdop Put) = ret SN U tt.
Proof.
exact (sm_law_get_put S X (N V)).
Qed.

Lemma sn_law_get_get (D : DCPO) (f : CONT St (CONT_DCPO St (SN D))) :
bind SN St D (fonc (sdop Get) tt) (bindFC SN St D (fonc (sdop Get) tt) f) =
bind SN St D (fonc (sdop Get) tt) (diagC St (SN D) f).
Proof.
exact (sm_law_get_get S X (N V) D f).
Qed.

Lemma sn_law_put_bot (D : DCPO) (s : St) :
bind SN U D (fonc (sdop Put) s) (of_set (SN D) (fun _ : unit => bot)) =
bot.
Proof.
exact (sm_law_put_bot S X (N V) D s).
Qed.

(* congruent trees have the same weakest preconditions *)
Theorem swp_cong (D : DCPO) (m1 m2 : itree F D) (Q : CONT (DS D) V) (s : St) :
@mcong (itree_monad F) (state_eqn S X) D m1 m2 ->
swp D m1 Q s = swp D m2 Q s.
Proof.
exact (dowp_cong V St sname (sLf F) (sBf F) sdop (state_eqn S X)
  (state_eqn_sound S X SN sdop sn_law_put_put sn_law_put_get
     sn_law_get_put sn_law_get_get sn_law_put_bot) D m1 m2 Q s).
Qed.

End StateWp.
