From Stdlib Require Import FunctionalExtensionality ProofIrrelevance Lia.
From Domain Require Export CPO Exp Product Kleene Unit.


Lemma lub_fonc_fmap{A:Type}{B: DCPO}
(S: Setof (EXP A B))
(Hd : is_directed (P := EXP_Poset A B) S) :
 is_lub (P := EXP_Poset A B) S (fun x : A => 
 lub (d := B) (fmap S (fun f => f x)) (directed_proj S x Hd)).
Proof.
exact (lub_proj S Hd).
Qed.


Lemma lub_mono{A B : DCPO}(K : Setof (EXP A B))
(Hd : is_directed (P := (EXP_Poset A B)) K) :
(forall f, member K f -> is_monotonic f) ->
is_monotonic (lub (d := EXP_DCPO A B) K Hd).
Proof.
intros Ha x y Hle.
cbn.
apply forallex_lelub.
intros b (g & Hmg & Heq); subst.
exists (g y); split; [| now apply (Ha _ Hmg)].
now exists g.
Qed.



Lemma proj_fmap{D}{C :Poset}
 (S : Setof (EXP_Poset D C)) (d:D):
    proj S d = fmap S (fun f => f d).
Proof.
reflexivity.
Qed.

Lemma lub_cont{A B : DCPO}(K : Setof (EXP A B))
(Hd : is_directed (P := (EXP_Poset A B)) K) :
(forall f, member K f -> is_continuous f) ->
is_continuous (lub (d := EXP_DCPO A B) K Hd).
Proof.
intros Ha.
assert (Hmon : is_monotonic (lub (d := EXP_DCPO A B) K Hd)).
{
 apply lub_mono; auto.
 intros f Hf.
 apply continuous_implies_monotonic.
 now apply Ha.
}
apply continuous_alt_implies_continuous; auto.
intros S HdS.
exists (monotonic_directed _ _ Hmon HdS).
cbn.
apply lub_is_minimal.
intros b (g & Hmg & Heq); subst.
destruct (Ha _ Hmg _ HdS) as (Hdg & Heqg).
rewrite Heqg.
apply forallex_lelub.
intros c (a & Hma & Heq); subst.
exists (lub (d := EXP_DCPO A B) K Hd a).
split.
-
 now exists a.
-
 cbn.
 apply lub_is_upper.
 now exists g.
Qed.    

(* continuity into a function space is pointwise *)
Lemma exp_is_continuous{P : DCPO}{A : Type}{B : DCPO}
(f : P -> EXP A B) :
(forall a, is_continuous (fun x => f x a)) ->
is_continuous (P2 := EXP_DCPO A B) f.
Proof.
intro Ha.
rewrite continuous_iff_mono_commutes.
split.
-
 intros u v Hle a.
 exact (continuous_implies_monotonic _ (Ha a) u v Hle).
-
 intros S l Hd Hl.
 apply is_lub_pointwise.
 intro a.
 unfold proj.
 rewrite <- fmap_comp.
 exact (continuous_implies_commutes_with_lub _ (Ha a) _ _ Hd Hl).
Qed.

Record CONT (A B : DCPO)  : Type := 
{
 fonc :> EXP A B;
 cont : is_continuous fonc
}.

Arguments fonc {_} {_} _.
Arguments cont {_} {_} _.

Lemma CONT_equal{A B : DCPO}(c1 c2 : CONT A B):
 c1.(fonc) = c2.(fonc) -> c1 = c2.
 Proof.
 intros Heq.
 destruct c1; destruct c2.
 cbn in Heq; subst.
 f_equal.
 apply proof_irrelevance.
Qed.


Program Definition CONT_Poset (A B : DCPO) : Poset :=
{|
 carrier := CONT A B;
 ord := fun x y =>
  ord (p := EXP_Poset A B) (fonc x) (fonc y)
|}.

Next Obligation.
intros.
apply refl.
Qed.

Next Obligation.
intros.
cbn in *.
intro a .
eapply trans; eauto.
Qed.

Next Obligation.
intros.
apply CONT_equal.
apply (antisym (p := EXP_Poset A B)); auto.
Qed.

Lemma fonc_is_monotonic{A B : DCPO}:
is_monotonic (P1 := CONT_Poset A B) (P2 := EXP_Poset A B) fonc.
Proof.
intros x y Hle;auto.
Qed.


Lemma fonc_is_rev_monotonic{A B : DCPO}:
is_rev_monotonic (P1 := CONT_Poset A B) (P2 := EXP_Poset A B) fonc.
Proof.
intros x y Hle;auto.
Qed.

Lemma directed_iff{A B : DCPO}(S: Setof (CONT A B)):
is_directed (P := CONT_Poset A B) S <-> 
is_directed (P := EXP_Poset A B) (fmap S fonc).
Proof.
split; intro Hd.
-
 apply (monotonic_directed (P1 := CONT_Poset A B) (P2 := EXP_Poset A B));
 auto; apply fonc_is_monotonic.
-
apply (rev_monotonic_directed (P1 := CONT_Poset A B) (P2 := EXP_Poset A B))
 with (f := fonc); auto; apply fonc_is_rev_monotonic.
Qed.


Lemma lub_fonc_cont{A B : DCPO}(S: Setof (CONT A B))
(Hd : is_directed (P := CONT_Poset A B) S) :
is_continuous
  (lub (d := EXP_DCPO A B) (fmap S fonc) (proj1 (directed_iff S) Hd)).
Proof.
apply lub_cont.
intros f (g & Hmf & Heq); subst.
now destruct g.
Qed.

Definition CONT_lub{A B : DCPO}(S: Setof (CONT A B))
(Hd : is_directed (P := CONT_Poset A B) S) : CONT A B :=
{|
 fonc := lub (d := EXP_DCPO A B) (fmap S fonc) (proj1 (directed_iff S) Hd);
 cont := lub_fonc_cont S Hd
|}.

Lemma CONT_lub_is_lub{A B : DCPO}(S: Setof (CONT A B))
(Hd : is_directed (P := CONT_Poset A B) S) :
is_lub (P := CONT_Poset A B) S (CONT_lub S Hd).
Proof.
apply (is_lub_fmap_rev
 (P1 := CONT_Poset A B) (P2 := EXP_Poset A B)) with (f := fonc).
-
 split; [apply fonc_is_monotonic | apply fonc_is_rev_monotonic].
-
 apply (lub_is_lub (d := EXP_DCPO A B)).
Qed.

Definition CONT_DCPO (A B : DCPO) : DCPO :=
{|
dcpo_poset := CONT_Poset A B;
lub := CONT_lub;
lub_is_lub := CONT_lub_is_lub
|}.


Program Definition CONT_CPO (A : DCPO) (B : CPO) :=
{| dcpo_cpo := CONT_DCPO A B;
   bot := {| fonc := fun _ => bot|}
|}.

Next Obligation.
intros.
apply cst_is_continuous.
Qed.

Next Obligation.
intros.
cbn.
intro d.
apply bot_least.
Qed.

Lemma comp_mono_snd{A:Type}{B C : Poset}
(f : B -> C):
is_monotonic f ->
is_monotonic
(P1 := EXP_Poset A B)
(P2 := EXP_Poset A C)
(fun (g : A -> B) => f ° g).
Proof.
intros Hm h h' Hle x.
apply Hm,Hle.
Qed.


Lemma comp_cont_snd{A:Type}{B C : DCPO}
(f : B -> C):
is_continuous f ->
is_continuous
(P1 := EXP_DCPO A B)
(P2 := EXP_DCPO A C)
(fun (g : A -> B) => f ° g).
Proof.
intro Hc.
rewrite continuous_iff_mono_commutes.
specialize Hc as Hcl.
rewrite continuous_iff_mono_commutes in Hcl.
destruct Hcl as (Hm & Hcl).
split; [now apply comp_mono_snd |].
cbn.
intros S l Hd Hl.
apply is_lub_pointwise.
intro a.
unfold proj.
rewrite <- fmap_comp.
specialize (is_lub_pointwise_inv S l Hd Hl a) as Hla.
specialize (Hcl _ _ (directed_proj S a Hd) Hla).
unfold proj in Hcl.
rewrite <- fmap_comp in Hcl.
exact Hcl.
Qed.

Lemma if_monotonic
  (X Y : Poset) (f g : X -> Y) (Hf : is_monotonic f) (Hg : is_monotonic g) : 
@is_monotonic _ (EXP_Poset _ _) (fun x (b : bool) => if b then f x else g x).
Proof.
intros u v Hle [ | ] ; [now apply Hf | now apply Hg].
Qed.


Lemma seq_monotonic_snd_gen (X : Type) (Y : DCPO) (f : (X -> Y) -> Y) :
@is_monotonic (EXP_Poset _ _) _ (fun g : X -> Y => f g) ->
is_monotonic (fun y => f (fun _ => y)).
Proof.
intros Hm u v Hle.
apply Hm.
now intros _.
Qed.

Lemma if_continuous
  (X Y : DCPO) (f g : X -> Y) (Hf : is_continuous f) (Hg : is_continuous g) : 
@is_continuous _ (EXP_DCPO _ _) (fun x (b : bool) => if b then f x else g x).
Proof.
rewrite continuous_iff_mono_commutes.
specialize (continuous_implies_monotonic _ Hf) as Hmf.
specialize (continuous_implies_monotonic _ Hg) as Hmg.
split; [now apply if_monotonic |].
intros S l Hd Hl.
apply is_lub_pointwise.
intros [ | ]; unfold proj; rewrite <- fmap_comp.
-
 exact (continuous_implies_commutes_with_lub _ Hf _ _ Hd Hl).
-
 exact (continuous_implies_commutes_with_lub _ Hg _ _ Hd Hl).
Qed.


Lemma cst_fun_is_continuous (X : Type) (Y : DCPO) :
@is_continuous Y (EXP_DCPO X Y) (fun (y : Y) (_ : X) => y).
Proof.
rewrite continuous_iff_mono_commutes.
split.
-
 now intros u v Hle x.
-
 intros S l Hd Hl.
 apply is_lub_pointwise.
 intro x.
 unfold proj.
 rewrite <- fmap_comp.
 change (is_lub (fmap S id) l).
 now rewrite fmap_id.
Qed.

Lemma seq_continuous_snd_gen (X : Type) (Y : DCPO) (f : (X -> Y) -> Y) :
@is_continuous (EXP_DCPO _ _) _ (fun g : X -> Y => f g) ->
is_continuous (fun y => f (fun _ => y)).
Proof.
intros  Hc.
exact (@comp_is_continuous Y (EXP_DCPO X Y) Y f
  (fun (y : Y) (_ : X) => y) Hc (cst_fun_is_continuous X Y)).
Qed.



Lemma is_monotononic_pair_snd{P1 P2 : Poset}
(y:P2):
is_monotonic
(P1 := P1)
(P2 := PROD_Poset  P2 P1)
(fun x  => (y, x)).
Proof.
intros u v Hle.
now split; [apply refl |].
Qed.


Lemma is_continuous_pair_snd{P1 P2 : DCPO}
(y:P2):
is_continuous 
(P1 := P1)
(P2 := PROD_DCPO  P2 P1)
(fun x  => (y, x)).
Proof.
specialize (id_is_continuous (P := PROD_DCPO P2 P1)) as Hc.
apply (is_continuous_snd_arg  _ Hc y).
Qed.


Lemma is_continuous_pair_fst{P1 P2 : DCPO}
(y:P2):
is_continuous 
(P1 := P1)
(P2 := PROD_DCPO  P1 P2)
(fun x  => (x, y)).
Proof.
specialize (id_is_continuous (P := PROD_DCPO P1 P2)) as Hc.
apply (is_continuous_fst_arg  _ Hc y).
Qed.



Lemma curry_mono{A B C:Poset}
(f: A * B -> C):
is_monotonic(P1 := PROD_Poset A B) (P2 := C) f ->
is_monotonic (P1 := A) (P2 := EXP_Poset B C)(curry f).
Proof.
intros Hm u v Hle y.
unfold curry.
apply Hm.
split; auto.
apply refl.
Qed.



Lemma curry_preserves_cont{A B C:DCPO}
(f: A * B -> C):
is_continuous(P1 := PROD_DCPO A B) (P2 := C) f ->
is_continuous (P1 := A) (P2 := EXP_DCPO B C)(curry f).
Proof.
intros Hc.
rewrite continuous_iff_mono_commutes.
split; [apply curry_mono;
 exact (continuous_implies_monotonic (P1 := PROD_DCPO A B) _ Hc) |].
intros S l Hd Hl.
apply is_lub_pointwise.
intro y.
unfold proj.
rewrite <- fmap_comp.
exact (continuous_implies_commutes_with_lub _
  (is_continuous_fst_arg _ Hc y) _ _ Hd Hl).
Qed.



Lemma uncurry_preserves_cont{A B C: DCPO} (f : A -> B -> C):
(forall a, is_continuous (f a)) ->
(forall b, is_continuous (fun a => f a b)) ->
is_continuous (P1 := PROD_DCPO A B) (P2 := C)(uncurry f).
Proof.
intros Hc1 Hc2.
now apply argwise_continuous.
Qed.




Definition eval{A B: DCPO}(p:  (CONT A B)* A) :=
fonc (fst p) (snd p).

Lemma eval_is_monotonic_snd{A B: DCPO}:
forall (a:A),
is_monotonic (P1 := CONT_Poset _  _)(fun f : CONT A B => eval (f,a)).
Proof.
intros a f g Hle.
apply Hle.
Qed.

Lemma eval_is_continuous_snd{A B: DCPO}:
forall (a:A),
is_continuous (P1 := CONT_DCPO _  _)(fun f : CONT A B => eval (f,a)).
Proof.
intro b.
rewrite continuous_iff_mono_commutes.
split; [apply eval_is_monotonic_snd |].
intros K l Hd Hl.
assert (Heq : l = lub (d := CONT_DCPO A B) K Hd)
 by now apply is_lub_lub_eq1.
subst l.
unfold eval; cbn.
apply (is_lub_set_eq (proj (fmap K fonc) b)).
-
 unfold proj.
 now rewrite <- fmap_comp.
-
 apply lub_is_lub.
Qed.

Lemma eval_is_continuous{A B: DCPO}:
is_continuous (P1 := PROD_DCPO (CONT_DCPO A B) A) eval.
Proof.
apply argwise_continuous;[now intros (f & Hc) | ].
intro b.
apply eval_is_continuous_snd.
Qed.


Lemma ffix_is_monotonic (X : CPO) :
@is_monotonic (CONT_DCPO _ _) _ (fun f : CONT X X => ffix (fonc f)).
Proof.
intros u v Hle.
unfold ffix.
rewrite (lub_or_bot_eq _
  (iterate_directed _ (continuous_implies_monotonic _ (cont u)))).
rewrite (lub_or_bot_eq _
  (iterate_directed _ (continuous_implies_monotonic _ (cont v)))).
apply forallex_lelub.
intros x (n & Hmn); subst.
exists  (iterate n bot (fonc v)).
split; [eexists; reflexivity | ].
apply iterate_mono_func; auto.
+ apply continuous_implies_monotonic.
  now destruct u.
+ apply continuous_implies_monotonic.
  now destruct v.
Qed.    




Lemma duplicate_arg_cont_aux{F0 F1 D0 D1: DCPO}
(h0 : F0 -> D0)(h1 : F1 -> D1):
is_continuous h0 -> is_continuous h1 ->
is_continuous (P1 := PROD_DCPO _ _)
(P2 := PROD_DCPO _ _)
 (fun xy: F0*F1 => (h0 (fst xy), h1 (snd xy))).
Proof.
intros Hh0 Hh1.
change (is_continuous (P1 := PROD_DCPO _ _)
(P2 := PROD_DCPO _ _) (fun xy:F0*F1 => ((h0°(@fst F0 F1)) xy, (h1°(@snd F0 F1)) xy))).
apply argwise_continuous; unfold comp; intro x ; cbn.
-
  remember (h0 x) as k.
  change (is_continuous (P2 := PROD_DCPO _ _) ((pair k)°h1)).
  apply comp_is_continuous; auto.
  apply is_continuous_pair_snd.
-
  remember (h1 x) as k.
  change (is_continuous (P2 := PROD_DCPO _ _) ((fun x => (x,k))°h0)).
  apply comp_is_continuous; auto.
  apply is_continuous_pair_fst.
Qed.



Lemma duplicate_arg_cont{D0 D1 E F: DCPO}
(g : D0 * D1 -> E)(h0 : F -> D0)(h1 : F -> D1):
is_continuous (P1 := PROD_DCPO _ _) g ->
is_continuous h0 -> is_continuous h1 -> 
is_continuous (fun x => g (h0 x, h1 x)).
Proof.
intros Hg Hh0 Hh1.
remember   (fun x : F => (h0 x, h1 x)) as f.
replace ((fun x : F => g (h0 x, h1 x)))  with (g ° f)
by (subst; reflexivity).
apply (comp_is_continuous (P2 := PROD_DCPO _ _)); auto.
clear g Hg E.
subst.
remember ((fun xy: F*F => (h0 (fst xy), h1 (snd xy)))) as h.
remember (fun x : F => (h0 x, h1 x)) as f.
replace f with (h°diagonal) by (subst; reflexivity).
apply (comp_is_continuous (P2 := PROD_DCPO _ _)).
-
  subst.
  now apply duplicate_arg_cont_aux.
-  
  apply diagonal_is_continuous.
Qed.  


Lemma eval_is_continuous_snd_dep{A B: DCPO}:
forall (F: CONT A  B ->A),
is_continuous (P1 := CONT_DCPO _  _) F ->
is_continuous (P1 := CONT_DCPO _  _)
(fun f : CONT A B => eval (f, F (fonc f))).
Proof.
intros F HcF.
apply (duplicate_arg_cont
(D0 := CONT_DCPO A B)
(D1 := A)
(E := B)
(F := CONT_DCPO A B) eval id F); auto.
- apply eval_is_continuous.
- apply id_is_continuous.
Qed.


Lemma iterate_is_continuous (X : CPO) :
forall n,
@is_continuous (CONT_DCPO _ _) _
(fun f : CONT_DCPO X X => iterate n bot (fonc f)).
Proof.
induction n as [ | n IH];
[cbn;apply (cst_is_continuous (P1 := CONT_DCPO _ _)) |].
cbn.
change
(fun f : CONT X X => (fonc f) (iterate n bot (fonc f))) with
(fun f : CONT X X => eval (f, (iterate n bot (fonc f)))).
cbn in *.
now apply (eval_is_continuous_snd_dep 
(fonc (Build_CONT (CONT_DCPO _ _) _ _ IH))).
Qed.



Lemma ffix_is_continuous (X : CPO) :
@is_continuous (CONT_DCPO _ _) _
(fun f : CONT X X => ffix (fonc f)).
Proof.
set (K := fun F : EXP (CONT X X) X =>
  exists n, F = fun (f : CONT X X) => iterate n bot (fonc f)).
assert (Hd : is_directed (P := EXP_Poset (CONT X X) X) K).
{
  split.
  {
    rewrite not_empty_member.
    exists (fun (f: CONT X X) => iterate 0 bot (fonc f)).
    now exists 0.
  }
  {
    intros x y (n & Hn) (m & Hm); subst.
    exists (fun (f: CONT X X) => iterate (max n m) bot (fonc f));
    repeat split.
    -
    eexists.
    reflexivity.
    -
    intro d.
    apply iterate_mono; [| lia].
    destruct d; cbn.
    now apply continuous_implies_monotonic.
    -
    intro d.
    apply iterate_mono; [| lia].
    destruct d; cbn.
    now apply continuous_implies_monotonic.
  }
}
assert (Heql : lub (d := (EXP_DCPO (CONT_DCPO X X) X)) K Hd =
 (fun f : CONT X X => ffix (fonc f))).
{
  extensionality d.
  cbn.
  unfold ffix.
  rewrite (lub_or_bot_eq _
    (iterate_directed _ (continuous_implies_monotonic _ (cont d)))).
  apply lub_eq.
  apply set_equal; intro x; split; intro Hmx.
  {
    destruct Hmx as (f & ((n & Hn) & Heq)); subst.
    now exists n.
  }
  {
    destruct Hmx as (n & Hn); subst.
    eexists.
    split.
    -
     eexists.
     reflexivity.
    - reflexivity.
  }     
}
rewrite <- Heql.
apply lub_cont.
intros f (n & Hn); subst.
apply iterate_is_continuous.
Qed.



Lemma fonc_is_continuous{A B:DCPO}:
is_continuous (P1 := CONT_DCPO A B)(P2 := EXP_DCPO A B) fonc.
Proof.
intros K HdK.
assert (Hd' : is_directed (P := EXP_Poset _ _)(fmap K fonc)).
{
  apply (monotonic_directed
  (P1 := CONT_Poset  _ _)
  (P2 := EXP_Poset _ _));auto.
  apply fonc_is_monotonic.
}
exists Hd'.
cbn.
apply (lub_irrel (P := EXP_DCPO A B)).
Qed.


Definition swap{X Y Z: Type}(f : X -> Y -> Z):=
  fun y x => f x y.

Lemma swap_preserves_mono{A B C D: DCPO}
(k : A -> CONT B C -> D):
(forall x, is_monotonic (P1 := CONT_Poset _ _)(k x )) ->
@is_monotonic (CONT_DCPO _ _) (EXP_DCPO _ _)(swap k).
Proof.
intros Ha u v Hle x.
unfold swap.
now apply Ha.
Qed.




Lemma swap_preserves_cont{A B C D: DCPO}
(k : A -> CONT B C -> D):
(forall x, is_continuous (P1 := CONT_DCPO _ _)(k x )) ->
@is_continuous (CONT_DCPO _ _) (EXP_DCPO _ _)(swap k).
Proof.
intros Ha.
apply exp_is_continuous.
intro x.
exact (Ha x).
Qed.




Lemma fonc_enough_for_mono
{A B C D:DCPO} (f : CONT A B -> CONT C D):
is_monotonic (P1 := CONT_Poset _ _ )(P2 := EXP_Poset _ _) (fonc ° f)
 -> is_monotonic (P1 := CONT_Poset _ _ )(P2 := CONT_Poset _ _) f.
Proof.
intros Hm u v Hle.
unfold comp in Hm.
cbn in *.
intro c.
now apply Hm.
Qed.


Lemma fonc_enough_for_cont
{A B C:DCPO} (f : A-> CONT B C):
is_continuous (P2 := EXP_DCPO _ _) (fonc ° f)
 -> is_continuous (P2 := CONT_DCPO _ _) f.
Proof.
unfold comp.
intros Hc.
rewrite continuous_iff_mono_commutes.
split.
-
 intros u v Hle.
 exact (continuous_implies_monotonic _ Hc u v Hle).
-
 intros K l Hd Hl.
 apply (is_lub_fmap_rev
  (P1 := CONT_Poset B C) (P2 := EXP_Poset B C)) with (f := fonc).
 +
  split; [apply fonc_is_monotonic | apply fonc_is_rev_monotonic].
 +
  rewrite <- fmap_comp.
  exact (continuous_implies_commutes_with_lub _ Hc _ _ Hd Hl).
Qed.



Lemma apply_cont_is_mono[X Y:DCPO]: 
is_monotonic (P2 := EXP_Poset _ _)
(fun (x:X) => (fun (k:CONT X Y) => fonc k x)).
Proof.
intros u v Hle x.
destruct x.
cbn.
apply continuous_implies_monotonic in cont0.
now apply cont0.
Qed.

Lemma apply_cont_is_cont[X Y:DCPO]: 
is_continuous (P2 := EXP_DCPO _ _)
(fun (x:X) => (fun (k:CONT X Y) => fonc k x)).
Proof.
apply exp_is_continuous.
intro k.
exact (cont k).
Qed.


Lemma mono_cont2
{A B C D: Poset}
(f : C -> D)
(h : A -> B -> C):
is_monotonic f ->
is_monotonic (P2 := EXP_Poset _ _) h ->
is_monotonic (P2 := EXP_Poset _ _) (fun (x:A) => (f ° (h x))).
Proof.
intros Hf Hh u v Hle x.
unfold comp.
apply Hf.
now apply Hh.
Qed.

Lemma comp_cont2
{A B C D: DCPO}
(f : C -> D)
(h : A -> B -> C):
is_continuous f ->
is_continuous (P2 := EXP_DCPO _ _) h ->
is_continuous (P2 := EXP_DCPO _ _) (fun (x:A) => (f ° (h x))).
Proof.
intros Hf Hh.
apply exp_is_continuous.
intro b.
apply (@comp_is_continuous A C D f (fun x => h x b) Hf).
exact (@comp_is_continuous A (EXP_DCPO B C) C
  (fun g : EXP B C => g b) h (apply_exp_cont b) Hh).
Qed.




Lemma comp_mono_fst{A B C:DCPO}
(g: A -> B):
is_monotonic
(P1 := CONT_DCPO B C)
(P2 := EXP_DCPO A C)
(fun (f:CONT B C) => (fonc f) ° g).
Proof.
intros h h' Hle x.
unfold comp.
destruct h as (h & Hch).
destruct h' as (h' & Hch').
cbn in *.
apply Hle.
Qed.

Lemma comp_cont_fst{A B C:DCPO}
(g: A -> B):
is_continuous
(P1 := CONT_DCPO B C)
(P2 := EXP_DCPO A C)
(fun (f:CONT B C) => (fonc f) ° g).
Proof.
apply exp_is_continuous.
intro a.
exact (eval_is_continuous_snd (g a)).
Qed.




Lemma comp_with_from_unit_is_monotonic
 [X Y : DCPO] (h : X -> Y):
 is_monotonic h ->
  is_monotonic (P1 := CONT_Poset _ _) (fun k => (h ° (fonc k)) (tt:UNIT_CPO)).
Proof.
intros Hc x y Hle.
unfold comp.
apply Hc, (Hle tt).
Qed. 


Lemma comp_with_from_unit_is_continuous
[X Y : DCPO] (h : X -> Y):
is_continuous h ->
 is_continuous (P1 := CONT_DCPO _ _) (fun k => (h ° (fonc k)) (tt:UNIT_CPO)).
 Proof.
 intros Hc.
 exact (@comp_is_continuous (CONT_DCPO UNIT_CPO X) X Y h
   (fun k : CONT UNIT_CPO X => eval (k, tt)) Hc
   (@eval_is_continuous_snd UNIT_CPO X tt)).
 Qed.



 Lemma apply_cont_to_cst_is_cont{A B : DCPO}
 (a:A): is_continuous (P1 := CONT_DCPO _ _) 
 (fun (f:CONT A B) => fonc f a).
 Proof.
 exact (eval_is_continuous_snd a).
 Qed.
 
 Lemma diag_fonc_is_cont
 {A B: DCPO}
 (f: A -> CONT A B):
  is_continuous (P2 := CONT_DCPO _ _) f
 -> is_continuous
   (fun x : A => fonc (f x) x).
 Proof.
 intro Hc.
 change (is_continuous ((uncurry (fonc ° f)) °diagonal)).
 apply (comp_is_continuous (P2 := PROD_DCPO _ _)); 
  [| apply diagonal_is_continuous].
 apply uncurry_preserves_cont.
 -
  intro a; unfold comp ; now destruct (f a).
 -
  intro b.
  unfold comp.
  change (is_continuous (fun x : A => uncurry fonc (f x, b))).
  apply (@duplicate_arg_cont (CONT_DCPO _ _) _ _ _
  (uncurry fonc) f (fun _ => b)); auto; [ | apply cst_is_continuous].
   apply (uncurry_preserves_cont (A := CONT_DCPO _ _)).
   +
    now intros (h & Hh).
   +
    clear f Hc b.
    intro a.
    cbn.
    apply apply_cont_to_cst_is_cont.
  Qed.  
 
  Lemma double_diag_fonc_is_cont{A B: DCPO}:
  is_continuous
  (P1 := CONT_DCPO _ (CONT_DCPO _ _))
  (P2 := EXP_DCPO _ _)
    (fun (f : CONT A(CONT_DCPO A B))
       (a : A) =>
     fonc (fonc f a) a).
 Proof.
 change (is_continuous (P1 := CONT_DCPO _ _)
 (P2 := EXP_DCPO _ _)
 (fun (f : CONT A( CONT_DCPO A B)) => (uncurry fonc) ° (fun s => (fonc f s, id s)))).
 apply  (@comp_cont2 (CONT_DCPO _ (CONT_DCPO _ _)) _
 (PROD_DCPO (CONT_DCPO _ _) _) _ (uncurry fonc)).
 -
  apply argwise_continuous.
 +
  cbn.
  intro h.
  now destruct h.
 +
  intro b.
  cbn.
  apply apply_cont_to_cst_is_cont.
 -
  cbn.
  match goal with
  | |- is_continuous ?ff =>
  change ff with (curry (uncurry ff))
  end.
  apply (curry_preserves_cont 
  (A := CONT_DCPO _ (CONT_DCPO _ _))(C := PROD_DCPO (CONT_DCPO _ _) _)).
  apply (uncurry_preserves_cont
   (A := CONT_DCPO _ (CONT_DCPO _ _))(C := PROD_DCPO (CONT_DCPO _ _) _)).
   +
    intros (f & Hcf).
    cbn.
    apply (@duplicate_arg_cont (CONT_DCPO _ _) _
    (PROD_DCPO _ _) _ id);auto;
    apply id_is_continuous.
   +
    intro a.
    cbn.
    unfold id.
    apply (@duplicate_arg_cont
    (CONT_DCPO _ _) _ (PROD_DCPO _ _) (CONT_DCPO _ _)  id);
    [apply id_is_continuous | | apply cst_is_continuous].
    apply apply_cont_to_cst_is_cont.
 Qed.
 