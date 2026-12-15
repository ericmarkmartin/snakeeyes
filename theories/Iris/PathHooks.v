From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result PathHooks.
From SnakeEyes.Iris Require Import Contract.

Section Hooks.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable m : hook_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition importer_spec := unary_spec runtime receiver (get_importer m).

  (* A negative cache hit still returns a Python object. *)
  Lemma run_cached entry p path w obj :
    stable_hit m path w obj ->
    importer_spec entry -∗ receiver p path -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned obj⌝ ∗ receiver p path ∗ runtime w None)%I.
  Proof.
    intros Hhit.
    iApply (run_unary_known runtime receiver (get_importer m) entry p path w (Returned obj) w).
    intros out after. by apply cached.
  Qed.
End Hooks.
