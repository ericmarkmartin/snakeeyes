From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Text SequenceStorage BuilderProfile
  BuildValue BuildFormat ObjectBuild.
From SnakeEyes.Iris Require Import Contract Effects ArgumentList Ownership Methods
  BuildValue ObjectReserve ObjectInput BuildTags.
From SnakeEyes.CAPI Require Import Reference Binding ObjectCall CString BuildValue
  BuildFormat HandleTable CheckedHandle BuildWords.
Require SnakeEyes.CAPI.VaList.

Section Bridge.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Variable tab : table Id.
  Local Notation profile := (model policy empty none system).
  Local Notation runtime := (state policy γ η ρ empty none system).
  Local Notation hold := (root γ).
  Local Notation owns := (at_pointer tab hold).
  Local Notation recv := (live owns).
  Local Notation read := (checked_read tab).
  Local Notation give := (publish_pointer tab).
  Local Notation worker := (raw policy γ η ρ empty none read give).

  Lemma pointer_transfer : ⊢ handover γ recv recv.
  Proof.
    iIntros "!>" (p x) "$". iIntros "(_ & _ & $)".
  Qed.

  Definition builds arity fn := reads_words (direct arity) (build_call fn) worker.
  Definition copies (project : VaList.projection Σ) fn :=
    reads_words (cursor project) (vcall fn) worker.

  Theorem direct_api arity fn :
    builds arity fn -∗ objects profile runtime owns owns arity fn.
  Proof.
    iIntros "Hfn".
    iApply (implements_words _ _ _ runtime owns profile owns with "Hfn").
    iApply (implements_build policy γ η ρ empty none system recv recv read give
      pointer_value owns with "[] [] []").
    - iApply pointer_transfer.
    - iApply checked_spec.
    - iApply publish_spec.
  Qed.

  Theorem cursor_api project fn :
    copies project fn -∗ via_copy profile runtime owns owns project fn.
  Proof.
    iIntros "Hfn".
    iApply (implements_words _ _ _ runtime owns profile owns with "Hfn").
    iApply (implements_build policy γ η ρ empty none system recv recv read give
      pointer_value owns with "[] [] []").
    - iApply pointer_transfer.
    - iApply checked_spec.
    - iApply publish_spec.
  Qed.

  (* Keep both the exact result identity and the original format
     bytes. A transfer never appears in the list of restored loans. *)
  Theorem wp_returning {V} (extra : val -> iProp Σ) (source : V -> list loc -> iProp Σ)
      (call : (loc * Qp) * V -> expr) p s v how args loans w :
    accepts how args.*1 s -> covers loans (inputs Retain args) ->
    let r := prediction policy empty none how (tagged_map snd args) w in
    returns_words source call worker extra -∗ cstring_fraction p.1 p.2 s -∗
    source v args.*2.*1 -∗ borrowed_list recv loans -∗
    borrowed_list recv (inputs Transfer args) -∗ runtime w None -∗
    WP call (p,v) {{ z,
      extra z ∗ ⌜val_to_loc z = Some (outcome_pointer tab r.1)⌝ ∗
      cstring_fraction p.1 p.2 s ∗ source v args.*2.*1 ∗ borrowed_list recv loans ∗
      success_refs hold r.1 ∗ runtime r.2 (pending r.1) }}.
  Proof.
    iIntros (Hs Hcover r) "Hfn Hf Hv Hl Hm Hw".
    iPoseProof (run_objects policy γ η ρ empty none system recv recv read give pointer_value owns
      s how args loans w Hs Hcover with "[] [] [] Hl Hm Hw") as "H".
    - iApply pointer_transfer.
    - iApply checked_spec.
    - iApply publish_spec.
    - iApply ("Hfn" with "Hf Hv").
      iApply (run_wand worker with "H"). iIntros (z) "H $ $".
      iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after [_ [-> ->]]) "[$ $]".
      unfold r. destruct (prediction policy empty none how (tagged_map snd args) w).1 as [x|e].
      + iDestruct "Href" as (h [Hh _]) "[-> Hx]". by iFrame.
      + iDestruct "Href" as %Hnull. done.
  Qed.

  Theorem wp_words {V} (source : V -> list loc -> iProp Σ)
      (call : (loc * Qp) * V -> expr) p s v how args loans w :
    accepts how args.*1 s -> covers loans (inputs Retain args) ->
    let r := prediction policy empty none how (tagged_map snd args) w in
    reads_words source call worker -∗ cstring_fraction p.1 p.2 s -∗
    source v args.*2.*1 -∗ borrowed_list recv loans -∗
    borrowed_list recv (inputs Transfer args) -∗ runtime w None -∗
    WP call (p,v) {{ z,
      ⌜val_to_loc z = Some (outcome_pointer tab r.1)⌝ ∗
      cstring_fraction p.1 p.2 s ∗ source v args.*2.*1 ∗ borrowed_list recv loans ∗
      success_refs hold r.1 ∗ runtime r.2 (pending r.1) }}.
  Proof.
    iIntros (Hs Hcover r) "Hfn Hf Hv Hl Hm Hw".
    iEval (rewrite trivial_return) in "Hfn".
    iPoseProof (wp_returning _ source call p s v how args loans w Hs Hcover
      with "Hfn Hf Hv Hl Hm Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (z) "[_ $]".
  Qed.
End Bridge.
