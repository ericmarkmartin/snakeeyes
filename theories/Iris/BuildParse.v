From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage BuilderProfile BuildValue.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator BuilderState
  PackState ObjectReserve GraphArguments.

Section Shared.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.

  Definition remaining (mode : ownership) x : iProp Σ :=
    match mode with Retain => root γ x | Transfer => emp end.

  (* The builder already reserves the system error. The parser will
     borrow that root, together with one more for arity errors. *)
  Definition shared w err :=
    (state policy γ η ρ empty none system w err ∗ root γ typ)%I.

  Definition suspended w :=
    (sequence_extra policy γ η w ∗ cache policy γ η empty ∗ root γ none)%I.

  Lemma parser_view w err :
    shared w err ⊣⊢
      argument_runtime γ ρ system typ (sequence_heap w) err ∗ suspended w.
  Proof.
    rewrite /shared /state /packing_state builder_graph /suspended.
    iSplit.
    - iIntros "[[[[Hs [Hv Hr]] Hcache] [Hnone Hsys]] Htyp]".
      iSplitR "Hr Hcache Hnone"; last by iFrame.
      iSplitL "Hs"; first done. iFrame "Hv". by iFrame.
    - iIntros "[[Hs [Hv [Hsys Htyp]]] [Hr [Hcache Hnone]]]". by iFrame.
  Qed.

  Lemma release_temporary t w err :
    root γ t -∗ shared w err -∗
    run (graph_drop γ) (Some t) (λ _, shared w err).
  Proof.
    iIntros "Ht [[[Hw Hcache] Hr] Htyp]".
    iPoseProof (run_builder_drop policy γ η ρ w err (Some t) with "Ht Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.
End Shared.
