From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract Effects Realization RealizeEffects ExceptionFilter.

(* This proof also applies to KeyError and AttributeError filters. *)
Lemma realize_filter {Σ O E H}
    (entry : binding Σ H (api_result (option O) E))
    (test : binding Σ E bool) (dismiss : binding Σ E unit) :
  realizable entry -> realizable test -> realizable dismiss ->
  realizable (filter_binding entry test dismiss).
Proof.
  iIntros (Hentry Htest Hclear x Φ) "H".
  iMod (Hentry x _ with "H") as ([key|e]) "H".
  - by iExists (Returned key).
  - iMod (Htest e _ with "H") as ([|]) "H".
    + iMod (Hclear e _ with "H") as (_) "H". by iExists (Returned None).
    + by iExists (Raised e).
Qed.

Lemma realize_catch {Σ O E H}
    (entry : binding Σ H (api_result O E))
    (test : binding Σ E bool) (dismiss : binding Σ E unit) :
  realizable entry -> realizable test -> realizable dismiss ->
  realizable (catch_binding entry test dismiss).
Proof.
  intros Hentry Htest Hclear. apply realize_filter; try done.
  apply realize_chain; [done|apply realize_pure].
Qed.
