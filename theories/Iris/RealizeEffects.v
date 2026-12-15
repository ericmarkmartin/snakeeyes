From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract Effects Argument Publication Realization.

Section Bindings.
  Context {Σ : gFunctors} {A B C E : Type}.

  Lemma realize_reindex (entry : binding Σ A B) (arg : C -> A) :
    realizable entry -> realizable (reindex_binding entry arg).
  Proof. intros Hentry x Φ. apply (Hentry (arg x)). Qed.

  Lemma realize_pure (value : A -> B) :
    realizable (pure_binding (Σ := Σ) (E := E) value).
  Proof. iIntros (x Φ) "H". by iExists (Returned (value x)). Qed.

  Lemma realize_chain (first : binding Σ A (api_result B E))
      (next : binding Σ B (api_result C E)) :
    realizable first -> realizable next -> realizable (chain_binding first next).
  Proof.
    iIntros (Hfirst Hnext x Φ) "H".
    iMod (Hfirst x _ with "H") as ([y|e]) "H".
    - by iApply (Hnext y).
    - by iExists (Raised e).
  Qed.

  Lemma realize_cleanup (call : binding Σ A (api_result B E)) (drop : binding Σ A unit) :
    realizable call -> realizable drop -> realizable (cleanup_binding call drop).
  Proof.
    iIntros (Hcall Hdrop x Φ) "H". iMod (Hcall x _ with "H") as (out) "H".
    iMod (Hdrop x _ with "H") as (_) "H". by iExists out.
  Qed.

  Lemma realize_publication (call : binding Σ A (api_result B E))
      (publish : binding Σ (api_result B E) C) :
    realizable call -> realizable publish -> realizable (publish_binding call publish).
  Proof.
    iIntros (Hcall Hpub x Φ) "H". iMod (Hcall x _ with "H") as (out) "H".
    by iApply (Hpub out).
  Qed.
End Bindings.
