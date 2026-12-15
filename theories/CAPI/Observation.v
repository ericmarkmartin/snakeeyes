From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Observation.
From SnakeEyes.CAPI Require Import Reference Binding.

Definition borrowed_result {W O E} (live : W -> O -> Prop) (address : W -> O -> loc)
    w (out : api_result O E) v :=
  borrowed live address w (encode_result (@Some O) None out).1 v.

Definition pointer_result {W E} (_ : W) (out : api_result (option loc) E) v :=
  pointer_value v (encode_result id None out).1.

Section Promote.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Lemma wp_promote_borrowed api v w out :
    borrowed_result live address w (out : api_result O E) v ->
    xnewref_spec runtime owned live address api -∗ runtime w (pending out) -∗
    WP Call (Val api) [Val v] {{ r, ⌜val_to_loc r = val_to_loc v⌝ ∗ new_ref_result runtime owned out w r }}.
  Proof.
    iIntros (Hv) "#Hretain Hw". destruct out as [x|e].
    - iApply ("Hretain" $! v (Some x) w None with "[] Hw"). done.
    - iApply ("Hretain" $! v None w (Some e) with "[] Hw"). done.
  Qed.
End Promote.
