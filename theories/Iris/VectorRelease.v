From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects RepeatCall.
From SnakeEyes.Iris Require Import Reference GraphHandles Ownership VectorArguments.

(* Deferred reclamation on the authoritative heap leaves the extra
   state untouched, even when the exception type differs from Id. *)
Section Release.
  Context `{Countable Id, !objectsG Σ Id} {W E : Type}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option E -> iProp Σ.

  Lemma release_result :
    ⊢ release_spec (vector_runtime γ heap rest) (@eq (option Id))
      (graph_handle γ) no_change (graph_drop γ).
  Proof.
    iIntros "!>" (v obj w err) "Hv Hw".
    iDestruct (reference_exact with "Hv") as "[-> Hx]".
    destruct obj as [x|]; last by iExists w; iFrame.
    iDestruct "Hw" as (rs) "[Hs Hr]".
    iExists (heap w),rs. iFrame "Hs Hx". iIntros "Hs".
    iExists w. iSplit; first done. iExists _. by iFrame.
  Qed.
End Release.
