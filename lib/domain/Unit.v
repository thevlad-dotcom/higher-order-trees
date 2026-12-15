From Stdlib Require Import Classical IndefiniteDescription.
From Domain Require Export Discrete.


Definition UNIT_Poset : Poset :=
{|
  carrier :=  unit;
  ord := discrete_le;
  refl := discrete_le_refl;
  trans := discrete_le_trans;
  antisym := discrete_le_antisym
|}.

    

Lemma unit_lub(T: Setof unit):
is_directed (P :=(UNIT_Poset)) T -> 
 {x : unit | is_lub (P :=(UNIT_Poset )) T x}.
Proof.
intro Hd.
rewrite  (@discrete_directed unit) in Hd; subst.
apply constructive_indefinite_description.
destruct Hd as (y & Heq);subst.
exists y.
apply @is_lub_single.
Qed.


Program Definition UNIT_DCPO : DCPO :=
    {|
      dcpo_poset := UNIT_Poset;
      lub  := fun S _ => tt
    |}.
    
Next Obligation.
cbn.
apply unit_lub in Hd.
destruct Hd; now destruct x.
Qed. 



Program Definition UNIT_CPO : CPO :=
    {|
      dcpo_cpo := UNIT_DCPO;
      bot  := tt
    |}.
    
Next Obligation.
destruct x.
constructor.
Qed. 