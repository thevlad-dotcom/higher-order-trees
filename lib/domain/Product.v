From Stdlib Require Import FunctionalExtensionality Logic.Eqdep. 
(*PropExtensionality IndefiniteDescription  Classical.*)
From Domain Require Export CPO.

Program Definition PROD_Poset(A B: Poset):= 
    {|
       carrier := A * B; 
       ord := fun x y => fst x <= fst y /\ snd x <= snd y;
       refl := ltac: (split; apply refl);
       (*trans := ltac:(cbn in *; split; eapply trans; eauto);*)
    |}.

Next Obligation.    
cbn in *; split; eapply trans; eauto.
Qed.

Next Obligation.
cbn in *; f_equal; apply antisym; auto.
Qed.

Lemma fst_is_monotonic{A B : Poset}: 
is_monotonic (P1 := PROD_Poset A B) fst.
Proof.
now intros (x,y) (u,v) (Hle,Hle').
Qed.


Lemma snd_is_monotonic{A B : Poset}: 
is_monotonic (P1 := PROD_Poset A B) snd.
Proof.
now intros (x,y) (u,v) (Hle,Hle').
Qed.


Lemma is_directed_fst{A B : Poset}(S: Setof (A*B)):
is_directed (P := PROD_Poset A B) S -> is_directed (fmap S fst).
Proof.
intro Hd.
apply (@monotonic_directed (PROD_Poset A B)); 
[ apply fst_is_monotonic | assumption].
Qed. 


Lemma is_directed_snd{A B : Poset}(S: Setof (A*B)):
is_directed (P := PROD_Poset A B) S -> is_directed (fmap S snd).
Proof.
intro Hd.
apply (@monotonic_directed (PROD_Poset A B)); 
[ apply snd_is_monotonic | assumption].
Qed. 


Lemma is_directed_cprod{A B : Poset}(S1 : Setof A)(S2 : Setof B):
is_directed S1 -> is_directed S2 -> 
 is_directed (P := PROD_Poset A B)  (cprod S1 S2).
Proof.
intros (Hne1 & Hd1) (Hne2 & Hd2).
split.
- 
 repeat rewrite not_empty_member in *|-.
 rewrite not_empty_member.
 destruct Hne1 as (a & Hma).
 destruct Hne2 as (b & Hmb).
 now exists (a,b). 
-
 intros (x1,y1) (x2,y2) (Hmx1 & Hmx2) (Hmy1 & Hmy2); cbn in *.
 destruct (Hd1 _ _ Hmx1 Hmy1) as (z1 & Hmz1 & Hlex1z1 & Hley1z1).
 destruct (Hd2 _ _ Hmx2 Hmy2) as (z2 & Hmz2 & Hlex2z2 & Hley2z2).
 exists (z1,z2); repeat split; auto.
Qed. 



Lemma is_lub_prod_fst{A B: Poset}(S : Setof (A*B))(l : A* B):
is_lub (P := PROD_Poset A B) S l ->
is_lub (fmap S fst) (fst l).
Proof.
intros  (Hu & Hm).
split; cbn in *.
-
 intros x ((p,q) & Hmt & Heq); cbn in *; subst.
 destruct l as (l,r); cbn in *.
 specialize (Hu _ Hmt).
 now inversion Hu.
-
 intros y Hu'.
 destruct l as (l,r); cbn in *.
 assert (Hu'' : is_upper (P := PROD_Poset A B) S (y,r)).
 {
    intros (u,v) Hmz.
    constructor; cbn in *.
    -
     apply Hu'.
     now exists (u,v).
    -
     now destruct (Hu _ Hmz).
 }
 now destruct (Hm _ Hu'').
 Qed.
 

 Lemma is_lub_prod_snd{A B: Poset}(S : Setof (A*B))(l : A* B):
 is_lub (P := PROD_Poset A B) S l ->
 is_lub (fmap S snd) (snd l).
 Proof.
 intros (Hu & Hm).
 split; cbn in *.
 -
  intros x ((p,q) & Hmt & Heq); cbn in *; subst.
  destruct l as (l,r); cbn in *.
  specialize (Hu _ Hmt).
  now inversion Hu.
 -
  intros y Hu'.
  destruct l as (l,r); cbn in *.
  assert (Hu'' : is_upper (P := PROD_Poset A B) S (l,y)).
  {
     intros (u,v) Hmz.
     constructor; cbn in *.
     -
     now destruct (Hu _ Hmz).
     -
      apply Hu'.
      now exists (u,v).
  }
  now destruct (Hm _ Hu'').
Qed.

Lemma is_prod_lub{A B: Poset}(S : Setof (A*B))(l : A* B):
is_lub (fmap S fst) (fst l) ->
 is_lub (fmap S snd) (snd l) ->
  is_lub (P := PROD_Poset A B) S l.
Proof.
intros (Hu1 & Hm1) (Hu2 & Hm2).
destruct l as (l,r).
cbn in *.
split.
-
 intros (p,q) Hmpq.
 constructor;cbn.
 +
  apply Hu1.
  now exists (p,q).
 +
  apply Hu2.
  now exists (p,q).
-
 intros (u,v) Huv.
 constructor;cbn.
 +
  apply Hm1.
  intros x ((s,t) & Hmst & Heq); subst; cbn.
  specialize (Huv _ Hmst).
  now inversion Huv.
 +
  apply Hm2.
  intros x ((s,t) & Hmst & Heq); subst; cbn.
  specialize (Huv _ Hmst).
  now inversion Huv.
Qed.  


Definition PROD_DCPO (A B : DCPO) : DCPO :=
{|
  dcpo_poset := PROD_Poset A B;
  lub := fun S Hd => 
    (lub (d:= A) (fmap S fst) (is_directed_fst _ Hd),
     lub (d := B)(fmap S snd) (is_directed_snd _ Hd));
  lub_is_lub := fun S Hd =>
    is_prod_lub S
      (lub (fmap S fst) (is_directed_fst _ Hd),
       lub (fmap S snd) (is_directed_snd _ Hd))
      (lub_is_lub _ (is_directed_fst _ Hd))
      (lub_is_lub _ (is_directed_snd _ Hd))
|}.

Program Definition PROD_CPO (A B : CPO) : CPO :=
{|
dcpo_cpo := PROD_DCPO A B;
bot := (@bot A, @bot B)
|}.

Next Obligation.
cbn; split; apply bot_least.
Qed.

Lemma prod_lub_dir{A B: DCPO}(S : Setof (A*B))
(Hd : is_directed (P := PROD_Poset A B) S) :
lub (d := PROD_DCPO A B) S Hd =
(lub (d := A) (fmap S fst) (is_directed_fst _ Hd),
 lub (d := B)(fmap S snd) (is_directed_snd _ Hd)).
Proof.
reflexivity.
Qed.


(* argument-wise monotonicity and continuity *)

Lemma is_monotonic_fst_arg{A B C: Poset}(f : A * B -> C):
is_monotonic (P1 := PROD_Poset A B) f -> 
forall b, is_monotonic (fun a => f (a, b)).
Proof.
intros Hm b a a' Hle.
apply Hm;  constructor; cbn; auto; apply refl.
Qed.

Lemma is_continuous_fst_arg{A B C: DCPO}(f : A * B -> C):
is_continuous (P1 := PROD_DCPO A B) f -> 
forall b, is_continuous (fun a => f (a, b)).
Proof.
intros Hc b.
rewrite continuous_iff_mono_commutes.
rewrite continuous_iff_mono_commutes in Hc.
destruct Hc as (Hm & Hc); split; [now apply is_monotonic_fst_arg |].
intros S l Hd Hlub.
rewrite <- fmap_cprod_single_right.
apply Hc.
- apply is_directed_cprod; auto.
  apply single_is_directed.
-
 apply is_prod_lub; cbn.
 +
  rewrite fmap_cprod_fst; auto.
  apply single_not_empty.
 +
 rewrite fmap_cprod_snd; [ | now destruct Hd].
 apply is_lub_single.
Qed. 
   

Lemma is_monotonic_snd_arg{A B C: Poset}(f : A * B -> C):
is_monotonic (P1 := PROD_Poset A B) f -> 
forall a, is_monotonic (fun b => f (a, b)).
Proof.
intros Hm a b b' Hle.
apply Hm;  constructor; cbn; auto; apply refl.
Qed.

Lemma is_continuous_snd_arg{A B C: DCPO}(f : A * B -> C):
is_continuous (P1 := PROD_DCPO A B) f -> 
forall a, is_continuous (fun b => f (a, b)).
Proof.
intros Hc a.
rewrite continuous_iff_mono_commutes.
rewrite continuous_iff_mono_commutes in Hc.
destruct Hc as (Hm & Hc); split;
 [now apply is_monotonic_snd_arg |].
intros S l Hd Hlub.
rewrite <- fmap_cprod_single_left.
apply Hc.
- apply is_directed_cprod; auto.
  apply single_is_directed.
-
 apply is_prod_lub; cbn.
 +
  rewrite fmap_cprod_fst; [ | now destruct Hd].
  apply is_lub_single.
 +
  rewrite fmap_cprod_snd; auto. 
  apply single_not_empty.
Qed. 
   


Lemma argwise_monotonic{A B C: Poset}(f : A * B -> C):
(forall a, is_monotonic (fun b => f (a, b))) ->
(forall b, is_monotonic (fun a => f (a, b))) ->
is_monotonic (P1 := PROD_Poset A B) f.
Proof.
intros Hma Hmb (a,b) (a',b') (Ha,Hb); cbn in *.
apply trans with (y := f(a', b)).
-
 now apply Hmb.
-
now apply Hma.
Qed.


Lemma argwise_continuous{A B C: DCPO}(f : A * B -> C):
(forall a, is_continuous (fun b => f (a, b))) ->
(forall b, is_continuous (fun a => f (a, b))) ->
is_continuous (P1 := PROD_DCPO A B) f.
Proof.
intros Hca Hcb.
assert (Hfm : is_monotonic (P1 := PROD_Poset A B)f).
{
  apply argwise_monotonic; intro; 
  apply continuous_implies_monotonic; auto.
}
apply continuous_alt_implies_continuous; auto.
intros S Hd.
assert (Hfd : is_directed (fmap S f)) by
(apply monotonic_directed; auto).
exists Hfd.
destruct (Hca (lub (fmap S fst) (is_directed_fst _ Hd)) _
  (is_directed_snd _ Hd)) as (Hd1 & Heq1).
assert (E1 : f (lub S Hd) = lub _ Hd1) by exact Heq1.
rewrite E1.
apply lub_is_minimal.
intros z (y & Hmy & Heqz).
destruct (Hcb y _ (is_directed_fst _ Hd)) as (Hd2 & Heq2).
assert (E2 : z = lub _ Hd2) by (rewrite Heqz; exact Heq2).
rewrite E2.
apply lub_is_minimal.
intros z' (x & Hmx & Heqz'); subst z'.
destruct Hmx as ((u,v) & Hmuv & Heq).
destruct Hmy as ((a,b) & Hmab & Heq').
subst; cbn.
destruct (proj2 Hd _ _ Hmuv Hmab) as
  ((l,r) & Hmlr & (Hel1 & Hler1) & (Hlel2 & Hler2)); cbn in *.
apply trans with (y := f (l,r)).
-
 apply Hfm; split; auto.
-
 apply lub_is_upper.
 now exists (l,r).
Qed.


(* n-ary product *)
Definition Prodn(A:Type) (n:nat) : Type :=
nat_rect (fun _ => Type) unit (fun _ T => (A * T)%type) n.

Global Obligation Tactic := idtac.
Program Definition unit_Poset : Poset :=
{|
  carrier := unit;
  ord := eq;
  refl := @eq_refl unit;
  trans := @eq_trans unit;
|}.

Next Obligation.
intros x y H _; exact H.
Qed.

Definition Prodn_Poset(A:Poset) (n:nat) : Poset :=
nat_rect (fun _ => Poset) unit_Poset (fun _ P => PROD_Poset A P) n.


Lemma unit_directed: forall (S: Setof unit),
is_directed (P := unit_Poset) S <-> S = single tt.
Proof.
split; intro Hd.
-
 destruct Hd as (Hne & _).
 rewrite not_empty_member in Hne.
 destruct Hne as (x & Hmx).
 destruct x; subst.
 apply set_equal; split; intros Hm.
 +
  destruct x; subst;apply member_single.
 +
  rewrite member_single_iff in Hm; now subst.
-
 subst.
 apply @single_is_directed.
Qed.    

Program Definition unit_DCPO : DCPO :=
{|
dcpo_poset := unit_Poset;
lub := fun (_:Setof unit) _ => tt;
|}.

Next Obligation.
intros S Hd.
cbn.
rewrite unit_directed in Hd;subst.
apply @is_lub_single.
Qed.



Definition Prodn_DCPO(A:DCPO) (n:nat) : DCPO :=
nat_rect (fun _ => DCPO) unit_DCPO (fun _ P => PROD_DCPO A P) n.


Lemma unit_compact : forall (x:unit),
is_compact  (D := unit_DCPO) x <-> x = tt.
Proof.
intros x; destruct x; subst; auto;split; intros; auto.
intros S Hd Hle.
rewrite unit_directed in Hd; subst.
now exists tt.
Qed.

(* another order on finite products, isomorphic to the one above *)

Inductive Prodn_le{A:Poset}: forall n, Prodn A n -> Prodn A n -> Prop :=
|tt_le : Prodn_le 0 tt tt
|star_le : forall n (a a':A) p p', 
ord a a' -> Prodn_le n p p' -> Prodn_le (S n) (a,p) (a',p').



Lemma Prodn_le_refl{A:Poset}: forall n (p:Prodn A n), Prodn_le n p p.
Proof.
induction n; intro p; destruct p ; constructor; 
 [apply refl | now apply IHn].
Qed.


Lemma Prodn_le_trans{A:Poset}: forall n (p1 p2 p3:Prodn A n),
 Prodn_le n p1 p2 -> Prodn_le n p2 p3 -> Prodn_le n p1 p3.
Proof.
induction n; intros p1 p2 p3 Hle1 Hle2; 
inversion Hle1; subst; inversion Hle2; subst.
-
 apply inj_pair2 in H0,H1,H2,H3;subst;auto.
-
 apply inj_pair2 in H2,H3,H6,H7;subst.
 injection H6; intros;  subst.
 constructor.
 + 
  eapply trans; eauto.
 + 
  eapply IHn; eauto.
Qed.


Lemma Prodn_le_antisym{A:Poset}: forall n (p1 p2:Prodn A n),
 Prodn_le n p1 p2 -> Prodn_le n p2 p1 -> p1 = p2.
Proof.
induction n; intros p1 p2 Hle1 Hle2; 
inversion Hle1; subst; inversion Hle2; subst.
-
 apply inj_pair2 in H0,H1,H2,H3;subst;auto.
-
 apply inj_pair2 in H2,H3,H6,H7;subst.
 injection H6 ; intros; subst.
 injection H7 ; intros; subst.
 f_equal.
+ now apply antisym.
+ now apply IHn.
Qed.

Definition Prodn_expl_Poset(A:Poset)(n:nat) : Poset :=
{|
  carrier := Prodn A n;
  ord := Prodn_le n;
  refl := Prodn_le_refl n;
  trans := Prodn_le_trans n;
  antisym := Prodn_le_antisym n
|}.
 

 
Definition P2C{A:Poset}(n:nat)(p:Prodn A n) : 
 @carrier (Prodn_Poset A n) :=
 nat_rect (fun n => Prodn A n -> Prodn_Poset A n) (fun _ => tt)
  (fun n' r (p' : Prodn A (S n')) => let (a, p1) := p' in (a, r p1)) n p.


Definition C2P{A:Poset}(n:nat)(c :@carrier (Prodn_Poset A n)): 
Prodn A n :=
 nat_rect (fun n => Prodn_Poset A n -> Prodn A n) (fun _ => tt)
  (fun n' r (c' : Prodn_Poset A (S n')) => let (a, p) := c' in (a, r p)) n c.


Lemma C2P2C{A:Poset}: forall n (c : Prodn_Poset A n),
P2C n (C2P n c) = c.
Proof.
induction n ; intros c; destruct c ; cbn ; auto.
f_equal; apply IHn.
Qed.


Lemma P2C2P{A:Poset}: forall n (p : Prodn A n),
C2P n (@P2C A n p) = p.
Proof.
induction n ; intros p; destruct p ; cbn ; auto.
f_equal; apply IHn.
Qed.

Definition P2C_BIJ{A:Poset}(n:nat) : 
BIJECTION (Prodn A n)(@carrier (Prodn_Poset A n)) :=
{|
    to := @P2C A n;
    from := @C2P A n;
    to_from := @C2P2C A n;
    from_to := @P2C2P A n
|}.


Lemma P2C_mono{A:Poset}: forall n (p p': Prodn A n),
Prodn_le n p p' -> 
(Prodn_Poset A n).(ord) (P2C n p)(P2C n p').
Proof.
induction n; intros p p' Hp; inversion Hp; subst; clear Hp; cbn;auto.
apply inj_pair2 in H2,H3; subst; cbn; split; [auto | apply IHn; auto].
Qed.


Lemma C2P_mono{A:Poset}: forall n (c c': Prodn_Poset A n),
(Prodn_Poset A n).(ord) c c' -> 
Prodn_le n (C2P n c) (C2P n c').
Proof.
induction n; intros c c' Hc; inversion Hc; subst; clear Hc; cbn;auto.
-
constructor.
-
 destruct c; destruct c' ; cbn in *.
 constructor; [auto | apply IHn; tauto].
Qed.

Program Definition P2C_Iso{A:Poset}(n:nat) : 
 Poset_ISOMORPHISM (Prodn_expl_Poset A n)  (Prodn_Poset A n) :=
 {|
   b := P2C_BIJ n; 
 |}.

Next Obligation.
intros A n x y Hle.
now apply P2C_mono.
Qed.

Next Obligation.
intros A n x y Hle.
now apply C2P_mono.
Qed.


Definition diagonal {A : Type}:=
  fun (x:A) => (x,x).

Lemma diagonal_is_monotonic {A : Poset}:
  is_monotonic (P2 := PROD_Poset A _) diagonal.
Proof.
unfold diagonal.
intros u v Hle.
constructor; apply Hle.
Qed.

Lemma diagonal_is_continuous{A : DCPO}:
is_continuous (P2 := PROD_DCPO A _) diagonal.
Proof.
intros K Hd.
assert (Hd' : is_directed (P := PROD_Poset _ _)(fmap K diagonal) ).
{
  apply (monotonic_directed (P2 := PROD_Poset _ _));auto;
  apply diagonal_is_monotonic.
}
exists Hd'.
unfold diagonal.
cbn.
f_equal; apply lub_eq; rewrite <- fmap_comp; unfold comp; cbn;
now rewrite fmap_id.
Qed.
