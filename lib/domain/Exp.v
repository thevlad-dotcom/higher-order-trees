From Stdlib Require Import FunctionalExtensionality PropExtensionality
 IndefiniteDescription Classical List Lia.
From Domain Require Export CPO Setof Finite.
Import ListNotations.

Definition EXP (D C: Type) : Type := D -> C.

Definition EXP_Poset (D: Type) (C: Poset):  Poset :=
  {|
    carrier := EXP D C;
    ord := fun f f' => forall d, ord (f d) (f' d);
    refl := ltac:(cbn;intros; apply refl);
    trans := ltac:(cbn;intros; eapply trans; eauto);
    antisym :=
      ltac:(cbn;intros;extensionality w ;apply antisym; auto)
  |}.

Program Definition EXP_PPO (D: Type) (C: PPO):  PPO :=
{| poset_ppo := EXP_Poset D C;
	pbot := fun _ => pbot
|}.

Next Obligation.
apply pbot_least.
Qed.


Definition proj{D : Type} {C : Poset} (S : Setof (EXP_Poset D C))(d : D) :=
fmap S (fun f => f d). 

  
Lemma directed_proj{D: Type} {C: Poset} :
  forall  (S: Setof (EXP_Poset D C)) (d:D),
    is_directed S -> is_directed (proj S d).
Proof.
intros S d (Hne & Hd).
split.
-   
  apply not_empty_member.
  apply not_empty_member in Hne.
  destruct Hne as (f & Hm).
  now exists (f d), f.
-
  intros x y Hm1 Hm2.
  destruct Hm1 as (f1 & Hm1 & Heq1).
  destruct Hm2 as (f2 & Hm2 & Heq2).
  destruct (Hd _ _ Hm1 Hm2) as (f & Hm & Hle1 & Hle2).
  subst.
  exists (f d); split; auto.
  now exists f.
Qed.


Lemma lub_proj{D : Type}{C : DCPO}: forall S
(Hd : is_directed S),
is_lub S
  (fun d : D =>
   lub (d:= C) (proj S d) (directed_proj S d Hd)).
Proof.
intros  S Hd.
split.
- 
  intros f Hm d.
  cbn in *.
  specialize (lub_is_lub  _ (directed_proj S d Hd)) as (Hu & _).
  apply (Hu (f d)).
  now  exists f.
-
  intros g Hu d.
  specialize (lub_is_lub  _ (directed_proj S d Hd)) as (_ &Hmm).
  apply Hmm; clear Hmm.
  intros x Hmx.
  destruct Hmx as (f & Hf & Heq).
  subst.
  specialize (Hu _ Hf).
  cbn in Hu.
  apply Hu.
Qed.


Definition EXP_DCPO (D: Type) (C: DCPO):  DCPO :=
{|
  dcpo_poset := EXP_Poset D C;
  lub := fun S Hd => (fun d => lub (proj S d) (directed_proj S d Hd));
  lub_is_lub := lub_proj
|}.

Lemma is_directed_lub{D:Type}{C:DCPO}(S:Setof (EXP D C))
(Hd : is_directed (P := EXP_Poset D C) S) :
lub (d := EXP_DCPO D C) S Hd =
(fun d =>  lub (proj S d) (directed_proj S d Hd)).
Proof.
reflexivity.
Qed.

Lemma is_lub_pointwise{A:Type}{B:DCPO}
(T : Setof (EXP A B)) (g : EXP A B) :
(forall a, is_lub (proj T a) (g a)) ->
is_lub (P := EXP_Poset A B) T g.
Proof.
intro Hall; split.
-
 intros f Hf a.
 destruct (Hall a) as (Hu & _).
 apply Hu.
 now exists f.
-
 intros h Hh a.
 destruct (Hall a) as (_ & Hmin).
 apply Hmin.
 intros x (f & Hf & Heq); subst.
 now apply Hh.
Qed.

Lemma is_lub_pointwise_inv{A:Type}{B:DCPO}
(T : Setof (EXP A B)) (g : EXP A B) :
is_directed (P := EXP_Poset A B) T ->
is_lub (P := EXP_Poset A B) T g ->
forall a, is_lub (proj T a) (g a).
Proof.
intros Hd Hl a.
assert (Heq : (fun d => lub (proj T d) (directed_proj T d Hd)) = g)
 by (apply (@is_lub_unique (EXP_Poset A B) T);
     [apply (lub_proj T Hd) | exact Hl]).
rewrite <- Heq.
apply lub_is_lub.
Qed.

Program Definition EXP_CPO (D: Type) (C: CPO):  CPO :=
{|
  dcpo_cpo := EXP_DCPO D C;
  bot := fun _ => bot;
|}.

Next Obligation.
intros.
cbn in *.
intros.
apply bot_least.
Qed.


Definition support{A B:Type}(f: A -> B)(b:B) : Setof A :=
  fun a => f a <> b.

Lemma apply_exp_cont
{A:Type}{B:DCPO}(a:A):
is_continuous (P1 := EXP_DCPO _ _) (fun f : EXP A B => f a).
Proof.
intros T HdT.
assert  (Hd: is_directed (P := B)
(fmap T
   (fun x : EXP A B =>
    x a))).
 {
 apply monotonic_directed; auto.
 intros u v Hle.
 cbn in Hle.
 apply Hle.
 }
 exists Hd.
 cbn.
 now apply lub_eq.
Qed.