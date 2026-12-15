From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup.
From SnakeEyes.Iris Require Import Contract Realization RealizeFilter ExceptionFilter
  FilteredLookup LookupPresence.

Section Lookup.
  Context {Σ : gFunctors} {A O E : Type}.
  Local Notation optional := (api_result (option O) E).

  Lemma realize_lookup (select : binding Σ (O * O) bool)
      (probe : binding Σ (O * O) optional) (read : binding Σ (O * O) (api_result O E))
      (test : binding Σ E bool) (clear : binding Σ E unit) :
    realizable select -> realizable probe -> realizable read ->
    realizable test -> realizable clear ->
    realizable (lookup_binding select probe read test clear).
  Proof.
    iIntros (Hselect Hprobe Hread Htest Hclear a Φ) "H".
    iMod (Hselect a _ with "H") as ([]) "H"; first by iApply (Hprobe a).
    by iApply (realize_catch read test clear Hread Htest Hclear a).
  Qed.

  Lemma realize_presence policy (read : binding Σ A optional)
      (release : binding Σ O unit) (notify : binding Σ E unit) :
    realizable read -> realizable release ->
    (policy = ReportUnraisable -> realizable notify) ->
    realizable (check_binding policy read release notify).
  Proof.
    iIntros (Hread Hrelease Hnotify a Φ) "H".
    iMod (Hread a _ with "H") as ([[value|]|e]) "H".
    - iMod (Hrelease value _ with "H") as (_) "H". by iExists (Returned true).
    - by iExists (Returned false).
    - destruct policy; first by iExists (Raised e).
      iMod (Hnotify eq_refl e _ with "H") as (_) "H". by iExists (Returned false).
  Qed.
End Lookup.
