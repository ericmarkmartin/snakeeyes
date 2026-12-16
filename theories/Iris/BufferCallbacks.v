From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit Codecs Text
  BufferExports BufferAccess BufferSnapshot LongInput LongConversion LongBuffer
  BufferScene BufferProxy BufferCallbacks.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Publication Loan
  GraphTransition GraphEdit GraphAnswer Realization BufferExports BufferAccess Scratch
  BufferScope BufferSnapshot LongInput LongBuffer LengthConversion GraphExport.
From SnakeEyes.Iris Require Import RootedOperation RealizePublication BufferRegistration.

Local Notation result := (api_result nat nat).
Local Notation response := (result * option nat)%type.
Local Notation ignore := (λ _, @None nat).
Definition reply data w (_ : option nat) :=
  let r := read_reply data w in (r.1,r.2,pending r.1.1).
Definition issue (r : response) := success_id r.1.

Section Execution.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat),
    !ghost_mapG Σ unit (export_view nat unit)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ η κ heap table).
  Local Notation reserve := (identity_binding (Σ := Σ) (A := unit)).
  Local Notation drop_relation := (LongConversion.release integers_in_text).

  Definition read := edit_step γ heap η reply ignore issue.
  Definition drop : binding Σ nat unit :=
    edit_step γ heap η (λ x w err, (tt,emit w (Dropped x err),err)) (@Some nat) ignore.
  Definition report : binding Σ (nat * diagnostic nat) result :=
    edit_step γ heap η
      (λ a w err, (Raised value_error,complaint a.2 err w,Some value_error)) ignore ignore.

  Lemma parser_correct : ⊢ parse_spec checked current hold read.
  Proof.
    iIntros "!>" (data w) "[Hw Htable]".
    destruct (read_resources data w) as [Hg [Ht Hout]].
    have Hl : live (heap (read_reply data w).2) (result_id (read_reply data w).1.1).
    { apply constant_live. by destruct (read_reply data w).1.1. }
    iApply (run_edit γ heap η reply ignore issue data w None _ Hg with "Hw []").
    - change (available (heap (read_reply data w).2) (pending (read_reply data w).1.1)).
      by destruct (read_reply data w).1.1.
    - change (available (heap (read_reply data w).2) (success_id (read_reply data w).1.1)).
      by destruct (read_reply data w).1.1.
    - done.
    - iIntros "Hw Href". iExists (read_reply data w).2.
      iSplit.
      { iPureIntro. apply read_known. unfold reply. by destruct (read_reply data w) as [[? ?] ?]. }
      unfold registered. cbn [reply fst snd]. rewrite Ht. iFrame.
      unfold issue. by destruct (read_reply data w).1.1.
  Qed.

  Lemma release_correct : ⊢ drop_value_spec current hold drop_relation drop.
  Proof.
    iIntros "!>" (x err w) "Hx [Hw Htable]".
    iApply (run_preserving γ heap η (λ z s e, (tt,emit s (Dropped z e),e))
      (@Some nat) ignore x w err _ with "Hw Hx"); [apply emitted_edit|done|done|].
    iIntros "Hw _". iExists (emit w (Dropped x err)). by iFrame.
  Qed.

  Lemma diagnostic_correct : ⊢ LongInput.report_spec checked current hold report.
  Proof.
    iIntros "!>" (s data err w) "Hx [Hw Htable]".
    iApply (run_edit with "Hw []"); [apply SameGraph| |done|done|].
    - apply constant_live. by unfold constants; set_solver.
    - iIntros "Hw _". iExists (complaint (describe s data) err w). iFrame.
      iPureIntro. by exists value_error.
  Qed.

  Definition entry := export_entry model current tt reserve reserve
    (request γ η κ) (notify γ η κ) (refuse γ η) (make γ η) drop
    (checked_entry read drop report).

  Theorem entry_correct : ⊢ rooted_operation current hold conversion entry.
  Proof.
    iApply (implement_export model current hold simple_flag local_cell local_cell
      (fields canonical) (export_ticket γ κ) tt reserve reserve
      (request γ η κ) (notify γ η κ) (refuse γ η) (make γ η) drop
      (checked_entry read drop report) eq_refl with "[] [] []").
    - by iIntros (p) "$".
    - iApply services_ready.
    - iApply release_correct.
    - iApply (implement_checked checked current hold read drop report).
      + iApply parser_correct.
      + iApply release_correct.
      + iApply diagnostic_correct.
  Qed.

  Lemma realize_entry : realizable entry.
  Proof.
    apply realize_export; try apply realize_identity.
    - apply realize_request.
    - apply realize_notify.
    - apply realize_edit.
    - apply realize_answer.
    - apply realize_edit.
    - apply realize_checked; apply realize_edit.
  Qed.
End Execution.
