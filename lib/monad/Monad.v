From Domain Require Export CPO Cont Discrete.

Set Implicit Arguments.

(* a function from a set, as a continuous function *)
Definition of_set (Y : Type) (C : DCPO) (k : Y -> C) :
CONT (discrete_DCPO Y) C :=
@Build_CONT (discrete_DCPO Y) C k (from_discrete_cont k).

Lemma of_set_continuous (Y : Type) (C : DCPO) :
is_continuous (P1 := EXP_DCPO Y C)
 (P2 := CONT_DCPO (discrete_DCPO Y) C) (@of_set Y C).
Proof.
apply (@fonc_enough_for_cont (EXP_DCPO Y C) (discrete_DCPO Y) C).
exact (@id_is_continuous (EXP_DCPO Y C)).
Qed.

(* monads on DCPOs *)
Unset Implicit Arguments.

Record MONAD : Type := {
  functor :> DCPO -> CPO;
  ret : forall D : DCPO, D -> functor D;
  ret_continuous : forall D : DCPO,
    is_continuous (P1 := D) (P2 := functor D) (ret D);
  bind : forall D E : DCPO,
    functor D -> CONT D (functor E) -> functor E;
  bind_continuous_fst :
    forall (D E : DCPO) (k : CONT D (functor E)),
    is_continuous (P1 := functor D) (P2 := functor E)
      (fun m => bind D E m k);
  bind_continuous_snd :
    forall (D E : DCPO) (m : functor D),
    is_continuous (P1 := CONT_DCPO D (functor E)) (P2 := functor E)
      (fun k => bind D E m k);
  bind_strict :
    forall (D E : DCPO) (k : CONT D (functor E)),
    bind D E (bot (c := functor D)) k = bot;
  ret_right :
    forall (D : DCPO) (m : functor D),
    bind D D m (@Build_CONT D (functor D) (ret D) (ret_continuous D)) = m;
  ret_left :
    forall (D E : DCPO) (a : D) (k : CONT D (functor E)),
    bind D E (ret D a) k = fonc k a;
  bind_assoc :
    forall (D E G : DCPO) (m : functor D)
      (k : CONT D (functor E)) (h : CONT E (functor G)),
    bind E G (bind D E m k) h =
    bind D G m
      (@Build_CONT D (functor G) (fun x => bind E G (fonc k x) h)
        (comp_is_continuous (fun m' => bind E G m' h) (fonc k)
          (bind_continuous_fst E G h) (cont k)))
}.

Arguments ret_continuous _ _ [_] _.
Arguments bind_continuous_fst _ _ _ _ [_] _.
Arguments bind_continuous_snd _ _ _ _ [_] _.

Set Implicit Arguments.

(* strict continuous monad morphisms *)
Record MONAD_MORPHISM (M1 M2 : MONAD) : Type := {
  mmor :> forall D : DCPO, M1 D -> M2 D;
  mmor_continuous : forall D : DCPO,
    is_continuous (P1 := M1 D) (P2 := M2 D) (mmor D);
  mmor_strict : forall D : DCPO, mmor D bot = bot;
  mmor_ret : forall (D : DCPO) (x : D),
    mmor D (ret M1 D x) = ret M2 D x;
  mmor_bind :
    forall (D E : DCPO) (m : M1 D) (k : CONT D (M1 E)),
    mmor E (@bind M1 D E m k) =
    @bind M2 D E (mmor D m)
      (@Build_CONT D (M2 E) (fun x => mmor E (fonc k x))
        (comp_is_continuous (mmor E) (fonc k)
          (mmor_continuous E) (cont k)))
}.

(* composition of monad morphisms *)
Lemma mmor_comp_bind (M1 M2 M3 : MONAD)
(g : MONAD_MORPHISM M2 M3) (f : MONAD_MORPHISM M1 M2)
(D E : DCPO) (m : M1 D) (k : CONT D (M1 E)) :
g E (f E (@bind M1 D E m k)) =
@bind M3 D E (g D (f D m))
 (@Build_CONT D (M3 E) (fun x => g E (f E (fonc k x)))
  (comp_is_continuous (fun m' => g E (f E m')) (fonc k)
   (comp_is_continuous (g E) (f E)
    (mmor_continuous g E) (mmor_continuous f E)) (cont k))).
Proof.
rewrite (@mmor_bind M1 M2 f D E m k).
etransitivity; [apply (@mmor_bind M2 M3 g D E) | ].
f_equal.
now apply CONT_equal.
Qed.

Definition mmor_comp (M1 M2 M3 : MONAD)
(g : MONAD_MORPHISM M2 M3) (f : MONAD_MORPHISM M1 M2) :
MONAD_MORPHISM M1 M3 :=
@Build_MONAD_MORPHISM M1 M3
 (fun D m => g D (f D m))
 (fun D => comp_is_continuous (g D) (f D)
  (mmor_continuous g D) (mmor_continuous f D))
 (fun D => eq_trans (f_equal (g D) (mmor_strict f D))
  (mmor_strict g D))
 (fun D x => eq_trans (f_equal (g D) (mmor_ret f D x))
  (mmor_ret g D x))
 (@mmor_comp_bind M1 M2 M3 g f).

(* coproduct of two monads, for strict continuous morphisms *)
Record COPRODUCT (M1 M2 : MONAD) : Type := {
  coproduct :> MONAD;
  in_left : MONAD_MORPHISM M1 coproduct;
  in_right : MONAD_MORPHISM M2 coproduct;
  from_coproduct :
    forall M : MONAD,
    MONAD_MORPHISM M1 M -> MONAD_MORPHISM M2 M ->
    MONAD_MORPHISM coproduct M;
  in_left_law :
    forall (M : MONAD) (f : MONAD_MORPHISM M1 M)
      (g : MONAD_MORPHISM M2 M) (D : DCPO) (m1 : M1 D),
    from_coproduct f g D (in_left D m1) = f D m1;
  in_right_law :
    forall (M : MONAD) (f : MONAD_MORPHISM M1 M)
      (g : MONAD_MORPHISM M2 M) (D : DCPO) (m2 : M2 D),
    from_coproduct f g D (in_right D m2) = g D m2;
  from_coproduct_unique :
    forall (M : MONAD) (f : MONAD_MORPHISM M1 M)
      (g : MONAD_MORPHISM M2 M) (h : MONAD_MORPHISM coproduct M),
    (forall D m1, h D (in_left D m1) = f D m1) ->
    (forall D m2, h D (in_right D m2) = g D m2) ->
    forall D m, from_coproduct f g D m = h D m
}.

(* arguments as before the move to DCPOs *)
Arguments mmor_comp_bind [M1 M2 M3] g f D E m k.
