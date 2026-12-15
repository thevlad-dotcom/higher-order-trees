From HO Require Export Cong ITMonad.

(* program equivalence on the new interaction trees *)
Section ITCong.

Variable A : Type.
Variable L : A -> DCPO.
Variable B : A -> DCPO.

(* the equations *)
Variable R : forall D : DCPO, IT A L B D -> IT A L B D -> Prop.

Definition it_cong (D : DCPO) : IT A L B D -> IT A L B D -> Prop :=
@mcong (ITM A L B) R D.

Variable M : MONAD.
Variable hd : forall a, CONT (L a) (M (B a)).

(* equivalent programs have the same interpretation *)
Theorem it_cong_sound :
(forall D m1 m2, R D m1 m2 ->
   interp_mor A L B M hd D m1 = interp_mor A L B M hd D m2) ->
forall D m1 m2, it_cong D m1 m2 ->
  interp_mor A L B M hd D m1 = interp_mor A L B M hd D m2.
Proof.
intros HR D m1 m2 H.
exact (@cong_sound (ITM A L B) R M (interp_mor A L B M hd) HR D m1 m2 H).
Qed.

End ITCong.
