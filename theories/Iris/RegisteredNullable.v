From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram.
From SnakeEyes.Iris Require Import Methods Ownership OperatorPhase CountedTransition
  RegisteredOutcome RegisteredResult.

Section Nullable.
  Context {S : Type} `{Countable Id}.
  Local Notation result := (api_result (option Id) Id).

  Definition close (release : Id -> option Id -> S -> S) (out : result) s :=
    match out with Returned (Some x) => release x None s | _ => s end.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation state := (counted γ pool η).

  Definition returned := RegisteredOutcome.returned γ pool η id (accepted_ref hold).

  (* Null with a clear indicator and null with an error require no
     result release. Any live result contributes its own occurrence. *)
  Theorem release_with release rs out t :
    returned rs out t ==∗ state (close release out t) rs (pending out).
  Proof.
    destruct out as [[x|]|e].
    - exact (RegisteredResult.release_with γ pool η release rs (Returned x) t).
    - by iIntros "[_ $]".
    - by iIntros "[_ $]".
  Qed.
End Nullable.
