From HO Require Export Cong ITMonad.

(* program equivalence on the new interaction trees *)
Section ITCong.

Variable A : Type.
Variables SL SB : A -> SADM DCPO.
Local Abbreviation L := (NL A SL SB).
Local Abbreviation B := (NB A SL SB).

(* the equations *)
Variable R : forall D : DCPO, IT A SL SB D -> IT A SL SB D -> Prop.

Definition it_cong (D : DCPO) : IT A SL SB D -> IT A SL SB D -> Prop :=
@mcong (ITM A SL SB) R D.

Variable M : MONAD.
Variable hd : forall a, CONT (L a) (M (B a)).

(* equivalent programs have the same interpretation *)
Theorem it_cong_sound :
(forall D m1 m2, R D m1 m2 ->
   interp_mor A SL SB M hd D m1 = interp_mor A SL SB M hd D m2) ->
forall D m1 m2, it_cong D m1 m2 ->
  interp_mor A SL SB M hd D m1 = interp_mor A SL SB M hd D m2.
Proof.
intros HR D m1 m2 H.
exact (@cong_sound (ITM A SL SB) R M (interp_mor A SL SB M hd) HR D m1 m2 H).
Qed.

End ITCong.
