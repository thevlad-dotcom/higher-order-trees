From Stdlib Require Import FunctionalExtensionality.
From HO Require Export Cong ITMonad.

Set Implicit Arguments.

(* a signature: operations, with functors for arguments and responses *)
Record SIG : Type :=
{ sA : Type; sLf : sA -> SADM DCPO; sBf : sA -> SADM DCPO }.

(* the arguments and the responses, at the trees *)
Abbreviation sL F := (NL (sA F) (sLf F) (sBf F)).
Abbreviation sB F := (NB (sA F) (sLf F) (sBf F)).

(* an effect signature: the arguments and responses are fixed DCPOs *)
Definition esig (A : Type) (L B : A -> DCPO) : SIG :=
{| sA := A; sLf := fun a => sconst DCPO (L a);
   sBf := fun a => sconst DCPO (B a) |}.

Arguments esig A L B : clear implicits.

(* the new trees, under the names used for the trees of the paper *)
Definition itree (F : SIG) (D : DCPO) : CPO := IT (sA F) (sLf F) (sBf F) D.

Definition itree_monad (F : SIG) : MONAD := ITM (sA F) (sLf F) (sBf F).

Definition fbot (F : SIG) (D : DCPO) : itree F D := bot.

Definition pure (F : SIG) (D : DCPO) (x : D) : itree F D :=
ret_tree (sA F) (sLf F) (sBf F) D x.

Definition fbind (F : SIG) (D E : DCPO) (m : itree F D)
(k : CONT D (itree F E)) : itree F E :=
cont_fun (bindC (sA F) (sLf F) (sBf F) D E k) m.

Definition trig (F : SIG) (a : sA F) (u : sL F a) : itree F (sB F a) :=
trigger (sA F) (sLf F) (sBf F) a u.

Lemma pure_is_continuous (F : SIG) (D : DCPO) :
is_continuous (P1 := D) (P2 := itree F D) (pure F D).
Proof.
apply ret_tree_continuous.
Qed.

Definition fret (F : SIG) (D : DCPO) : CONT D (itree F D) :=
retC (sA F) (sLf F) (sBf F) D.

Lemma fbind_pure (F : SIG) (D E : DCPO) (x : D) (f : CONT D (itree F E)) :
fbind (pure F D x) f = fonc f x.
Proof.
apply bind_ret_l.
Qed.

Lemma fbind_fret_left (F : SIG) (D E : DCPO) (x : D)
(f : CONT D (itree F E)) :
fbind (fonc (fret F D) x) f = fonc f x.
Proof.
apply fbind_pure.
Qed.

Lemma fbind_fbot (F : SIG) (D E : DCPO) (f : CONT D (itree F E)) :
fbind (fbot F D) f = fbot F E.
Proof.
apply bind_strict.
Qed.

Lemma fbind_fret_right (F : SIG) (D : DCPO) (m : itree F D) :
fbind m (fret F D) = m.
Proof.
exact (bind_ret_r (sA F) (sLf F) (sBf F) D m).
Qed.

Lemma fbind_is_continuous_fst (F : SIG) (D E : DCPO)
(f : CONT D (itree F E)) :
is_continuous (P1 := itree F D) (P2 := itree F E) (fun m => fbind m f).
Proof.
exact (cont (bindC (sA F) (sLf F) (sBf F) D E f)).
Qed.

Lemma fbind_is_continuous_snd (F : SIG) (D E : DCPO) (m : itree F D) :
is_continuous (P1 := CONT_DCPO D (itree F E)) (P2 := itree F E)
  (fun f => fbind m f).
Proof.
apply bind_continuous_f.
Qed.

Definition kcomp (F : SIG) (D E G : DCPO) (f : CONT D (itree F E))
(g : CONT E (itree F G)) : CONT D (itree F G) :=
@Build_CONT D (itree F G) (fun x => fbind (fonc f x) g)
  (comp_is_continuous (fun m => fbind m g) (fonc f)
     (@fbind_is_continuous_fst F E G g) (cont f)).

Lemma fbind_assoc (F : SIG) (D E G : DCPO) (m : itree F D)
(f : CONT D (itree F E)) (g : CONT E (itree F G)) :
fbind (fbind m f) g = fbind m (@kcomp F D E G f g).
Proof.
unfold fbind. etransitivity; [apply bind_assoc|].
f_equal. f_equal. now apply CONT_equal.
Qed.

Lemma fbind_is_continuous (F : SIG) (D E : DCPO) :
is_continuous
 (P1 := PROD_DCPO (itree F D) (CONT_DCPO D (itree F E)))
 (P2 := itree F E) (fun p => fbind (fst p) (snd p)).
Proof.
apply (@argwise_continuous (itree F D) (CONT_DCPO D (itree F E))
  (itree F E) (fun p => fbind (fst p) (snd p))).
- intro m. exact (@fbind_is_continuous_snd F D E m).
- intro k. exact (@fbind_is_continuous_fst F D E k).
Qed.

Global Instance Equivalence_itree_cong (F : SIG)
(R : forall D : DCPO, itree F D -> itree F D -> Prop) (D : DCPO) :
@Equivalence (itree F D) (@mcong (itree_monad F) R D).
Proof.
exact (@Equivalence_equiv (itree_monad F) R D).
Qed.

(* the constructions on trees are not unfolded from here on *)
Global Opaque bindC ret_tree trigger IT tfoldC tunfoldC NTS tnode tret.

(* arguments as before the move to DCPOs *)
Arguments fbind_fbot [F] D [E] f.
Arguments fbind_fret_left [F] D [E] x f.
Arguments fbind_pure [F] D [E] x f.
Arguments kcomp [F] D [E G] f g.
