From Stdlib Require Import IndefiniteDescription ProofIrrelevance.
From Domain Require Export CPO.

Inductive LIFT (A:Type) : Type :=
lift : A -> LIFT A
| lbot : LIFT A.

Arguments lift {_} _.
Arguments lbot {_}.

Program Definition LIFT_Poset(A:Poset):Poset :=
{|
carrier :=  LIFT A;
ord := fun x y => 
x = lbot \/ exists u v, x = lift u /\ y = lift v /\ u <= v;
|}.

Next Obligation.
destruct x; [right | now left].
exists c,c; repeat split; auto.
apply refl.
Qed.

Next Obligation.
destruct H as [Heq | (u & v & Hequ & Heqv & Hleuv)]; subst; 
[now left | right].
destruct H0 as [Habs | (u' & v' & Hequ' & Heqv' & Hleuv')]; subst; 
[discriminate | ].
injection Hequ'; intros; subst; clear Hequ'.
exists u,v'; repeat split; auto.
eapply trans; eauto.
Qed.

Next Obligation.
destruct H as [Heq | (u & v & Hequ & Heqv & Hleuv)]; subst;
destruct H0 as [Habs | (u' & v' & Hequ' & Heqv' & Hleuv')]; subst;
auto; try discriminate.
injection Hequ'; intros; subst; clear Hequ'.
injection Heqv'; intros; subst; clear Heqv'.
f_equal.
now apply antisym.
Qed.

Global Obligation Tactic := idtac.
Program Definition LIFT_PPO(A:Poset):PPO :=
{|
poset_ppo := LIFT_Poset A;
pbot := lbot;
|}.

Next Obligation.
intros a x.
destruct x.
-
 now left.
-
 apply refl.
Qed. 


Lemma lift_is_monotonic{A:Poset}:
is_monotonic (P1 := A) (P2 := LIFT_Poset A) lift.
Proof.
intros x y Hle.
right.
exists x, y; repeat split; auto.
Qed.


Lemma lift_is_rev_monotonic{A:Poset}:
is_rev_monotonic (P1 := A) (P2 := LIFT_Poset A) lift.
Proof.
intros x y Hle.
destruct Hle as [Habs | (u & v & Hequ & Heqv & Hle)];
[discriminate | subst].
injection Hequ; intros; subst.
injection Heqv; intros; now subst.
Qed.


Lemma is_directed_lift_right{A:Poset}(S : Setof A):
is_directed (P := A) S -> is_directed (P := LIFT_Poset A)
(fmap S lift).
Proof.
intro Hd.
apply @monotonic_directed ;auto.
apply lift_is_monotonic.
Qed.


Lemma no_lbot_all_lift{A:Type}(S: Setof (LIFT A)):
~member S lbot -> forall x,  member S x -> exists y, x = lift y.
Proof.
intros Hnm x Hm.
destruct x.
-
 now exists a.
- 
 contradiction.
Qed.

Lemma no_lbot_all_lift_sig {A:Type} (S: Setof (LIFT A)): ~member S lbot -> 
forall (u:{x : LIFT A | member S x}),exists y, proj1_sig u = lift y.
Proof.
intros Hnm (x &  Hmx).
cbn.
now apply no_lbot_all_lift in Hmx.
Qed.


Lemma no_lbot_sig_all_lift {A:Type} (S: Setof (LIFT A)): ~member S lbot
-> exists f  :{x : LIFT A | member S x} -> A, 
forall u, proj1_sig u = lift (f u).
Proof.
intro Hnm.
apply (functional_choice (fun (u:{x : LIFT A | member S x}) (v : A) =>
proj1_sig u = lift v)).
now apply  no_lbot_all_lift_sig.
Qed.


(* elements whose lifting is in S *)
Definition unlift{A:Type}(S: Setof (LIFT A)) : Setof A :=
fun a => member S (lift a).

Lemma unlift_directed{A:Poset}(S: Setof (LIFT A)):
is_directed (P := LIFT_Poset A) S ->
S <> single lbot ->
is_directed (unlift S).
Proof.
intros (Hne & Hd) Hns.
split.
-
 destruct (not_empty_not_single_2dif _ _ Hne Hns) as (y & Hmy & Hney).
 rewrite not_empty_member.
 destruct y as [a | ]; [now exists a | contradiction].
-
 intros a b Hma Hmb.
 destruct (Hd _ _ Hma Hmb) as (z & Hmz & Haz & Hbz).
 destruct z as [c | ].
 +
  exists c; repeat split; auto; now apply lift_is_rev_monotonic.
 +
  destruct Haz as [Habs | (u & v & _ & Habs & _)]; discriminate.
Qed.

Lemma lub_lift_unlift{A: DCPO}
(S: Setof (LIFT A))
(Hd : is_directed  (P := LIFT_Poset A) S)
(Hns : S <> single lbot) :
is_lub (P := LIFT_Poset A) S 
(lift (lub (d := A) (unlift S) (unlift_directed S Hd Hns))).
Proof.
split.
-
 intros x Hmx.
 destruct x as [c | ].
 + 
  apply lift_is_monotonic.
  now apply lub_is_upper.
 +
  now left.
-
 intros y Huy.
 destruct y as [d | ].
 {
    apply lift_is_monotonic.
    apply lub_is_minimal.
    intros a Hma.
    apply lift_is_rev_monotonic.
    now apply Huy.
 }   
 rewrite (is_upper_pbot_empty_single_iff (P := LIFT_PPO A)) in Huy.
 destruct Huy as [He | Hs]; [ | contradiction].
 now destruct (proj1 Hd).
Qed.

Definition LIFT_lub{A:DCPO}(S: Setof (LIFT A))
(Hd : is_directed  (P := LIFT_Poset A) S) : LIFT A :=
match oracle (S = single lbot) with
| left _ => lbot
| right Hns => lift (lub (d := A) (unlift S) (unlift_directed S Hd Hns))
end.

Lemma LIFT_lub_is_lub{A:DCPO}(S: Setof (LIFT A))
(Hd : is_directed  (P := LIFT_Poset A) S) :
is_lub (P := LIFT_Poset A) S (LIFT_lub S Hd).
Proof.
unfold LIFT_lub.
destruct (oracle (S = single lbot)) as [Heq | Hns].
-
 subst.
 apply @is_lub_single.
-
 apply lub_lift_unlift.
Qed.

Definition LIFT_DCPO(A:DCPO) : DCPO :=
 {|   
 dcpo_poset := LIFT_Poset A;
 lub := LIFT_lub;
 lub_is_lub := LIFT_lub_is_lub
 |}.


Program Definition LIFT_CPO (A:DCPO) : CPO :=
{| 
dcpo_cpo := LIFT_DCPO A;
bot := lbot
|}.

Next Obligation.
intros a x.
destruct x.
-
 now left.
-
 apply refl.
Qed.

(* inversion of the order and of lubs at a lifted element *)
Section LiftInv.

Variable D : DCPO.

Lemma lift_le_inv (a : D) (z : LIFT_Poset D) :
ord (p := LIFT_Poset D) (lift a) z ->
exists z', z = lift z' /\ a <= z'.
Proof.
intros [Habs | (u & v & Hu & Hv & Hle)]; [discriminate | ].
injection Hu; intros; subst.
now exists v.
Qed.

Lemma lift_lub_inv (S : Setof (LIFT D)) (l' : D) :
is_directed (P := LIFT_Poset D) S ->
is_lub (P := LIFT_Poset D) S (lift l') ->
is_directed (unlift S) /\ is_lub (unlift S) l'.
Proof.
intros Hd Hl.
assert (Hns : S <> single lbot).
{
 intro Heq; subst.
 assert (Habs : lift l' = lbot)
  by (apply (@is_lub_unique (LIFT_Poset D) (single lbot)); auto;
      apply (@is_lub_single (LIFT_Poset D))).
 discriminate.
}
split; [now apply unlift_directed | ].
specialize (lub_lift_unlift S Hd Hns) as Hl2.
assert (Heq : lift l' =
  lift (lub (d := D) (unlift S) (unlift_directed S Hd Hns)))
 by (apply (@is_lub_unique (LIFT_Poset D) S); auto).
injection Heq; intro Heq'.
rewrite Heq'.
apply lub_is_lub.
Qed.

End LiftInv.
