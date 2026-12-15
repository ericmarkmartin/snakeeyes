From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import VectorArguments.
From SnakeEyes.Iris Require Import Contract.

Section Count.
  Context {Σ : gFunctors} {V Id : Type}.
  Variable count : V -> nat -> bool -> Prop.

  (* A binding decides how it represents availability of a saved slot.
     That bit of information never contributes to the argument count. *)
  Definition nargs_spec (entry : binding Σ V nat) : iProp Σ :=
    (□ ∀ v n saved, ⌜count v n saved⌝ -∗ run entry v (λ m, ⌜m = n⌝))%I.

  (* The returned count splits the flat values at the keyword boundary,
     including when the first positional argument is a method receiver. *)
  Lemma run_count_parameters entry v saved (a : vector_args Id) :
    count v (positional_count a) saved -> nargs_spec entry -∗
    run entry v (λ n, ⌜decode_vector n (vector_values a) (vector_keys a) = Some a⌝)%I.
  Proof.
    iIntros (Hv) "#Hentry".
    iPoseProof ("Hentry" $! v (positional_count a) saved with "[//]") as "H".
    iApply (run_wand with "H"). iIntros (n) "->". iPureIntro. apply decode_flattened.
  Qed.
End Count.
