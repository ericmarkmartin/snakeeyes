From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheProfile CacheObservation.
From SnakeEyes.Iris Require Import Contract Ownership CountedTransition CacheClassifier
  RegisteredReply RegisteredStorage RegisteredCache Realization.

Definition code {E} (out : api_result bool E) :=
  (encode_result (λ b : bool, if b then 1%Z else 0%Z) (-1)%Z out).1.

Section Run.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {S : Type} `{!ghost_varG Σ (S * option Id)}.
  Variable p : program S Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation state := (counted γ pool η).
  Local Notation op := (services p pool γ η).
  Local Notation entry :=
    (classify_open (profile p) (opened p γ pool η) op (registered γ pool η)).

  (* The witness includes the call's observed status. The final roots
     outside the exception slot agree exactly with the caller's input.
     The input loan is always returned, including after a callback. *)
  Definition finished name rs out after z :=
    (⌜z = code out⌝ ∗ root γ name ∗ state after rs (pending out))%I.

  Theorem run_observation name s rs out after :
    supported p pool -> observation p name s = (out,after) ->
    root γ name -∗ state s rs None -∗ run entry name (finished name rs out after).
  Proof.
    iIntros (Hok Hanswer) "Hname Hw".
    iPoseProof (run_open (profile p) (opened p γ pool η) (root γ) op (registered γ pool η)
      name (s,rs) with "[] Hname Hw") as "H".
    { iApply (supplied p pool γ η Hok). }
    iApply (run_wand with "H"). iIntros (z) "[Hname H]".
    iDestruct "H" as (result final Hrun) "[Hz Hw]".
    apply observation_exact in Hrun. rewrite Hanswer in Hrun. destruct Hrun as [-> ->].
    iFrame "Hname". iSplitL "Hz"; first iExact "Hz". iExact "Hw".
  Qed.

  Theorem execute name s rs out after :
    supported p pool -> observation p name s = (out,after) ->
    root γ name -∗ state s rs None ==∗ ∃ z, finished name rs out after z.
  Proof.
    iIntros (Hok Hanswer) "Hname Hw".
    iPoseProof (run_observation name s rs out after Hok Hanswer with "Hname Hw") as "Hr".
    by iApply (realize_open (profile p) (opened p γ pool η) op (registered γ pool η)
      (realize_services p pool γ η) name (finished name rs out after)).
  Qed.
End Run.
