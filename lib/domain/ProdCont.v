From Domain Require Export Product.

(* projections and pairing are continuous *)
Lemma fst_is_continuous (A B : DCPO) :
is_continuous (P1 := PROD_DCPO A B) (P2 := A) fst.
Proof.
apply continuous_iff_mono_commutes; split.
-
 apply fst_is_monotonic.
-
 intros S l Hd Hl.
 now apply is_lub_prod_fst.
Qed.

Lemma snd_is_continuous (A B : DCPO) :
is_continuous (P1 := PROD_DCPO A B) (P2 := B) snd.
Proof.
apply continuous_iff_mono_commutes; split.
-
 apply snd_is_monotonic.
-
 intros S l Hd Hl.
 now apply is_lub_prod_snd.
Qed.

Lemma pairing_is_continuous (P A B : DCPO) (f : P -> A) (g : P -> B) :
is_continuous (P1 := P) (P2 := A) f ->
is_continuous (P1 := P) (P2 := B) g ->
is_continuous (P1 := P) (P2 := PROD_DCPO A B) (fun x => (f x, g x)).
Proof.
intros Hf Hg.
apply continuous_iff_mono_commutes in Hf, Hg.
destruct Hf as (Hfm & Hfc).
destruct Hg as (Hgm & Hgc).
apply continuous_iff_mono_commutes; split.
-
 intros x y Hle.
 split; [now apply Hfm | now apply Hgm].
-
 intros S l Hd Hl.
 apply (@is_prod_lub A B); cbn; rewrite <- fmap_comp.
 +
  exact (Hfc S l Hd Hl).
 +
  exact (Hgc S l Hd Hl).
Qed.
