From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit Codecs Text
  BufferExports BufferAccess BufferSnapshot LongInput LongConversion LongBuffer
  BufferScene BufferProxy BufferCallbacks.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Publication Loan
  GraphTransition GraphEdit GraphAnswer Realization BufferExports BufferAccess Scratch
  BufferScope BufferSnapshot LongInput LongBuffer LengthConversion GraphExport.

Section Services.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat),
    !ghost_mapG Σ unit (export_view nat unit)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation hold := (root γ).
  Local Notation state := (registered γ η κ heap table).
  Local Notation row := (export_ticket γ κ).
  Local Notation cell := (fields canonical).
  Local Notation reserve := (identity_binding (Σ := Σ) (A := unit)).
  Local Notation ignore := (λ _, @None nat).

  Definition request := get_entry γ η κ heap table canonical get.
  Definition notify := close_entry γ η κ heap table canonical (λ _, BufferScene.finish).
  Definition refuse : binding Σ nat nat :=
    edit_step γ heap η (λ _ w _, (BufferScene.type_error,emit w Refusal,Some BufferScene.type_error))
      ignore ignore.
  Definition make := graph_answer γ heap η duplicate.

  Lemma readable_proxy : ⊢ readable image state cell row.
  Proof.
    iIntros "!>" ([] i w) "[[%Hcanonical Hticket] _] [_ Htable]".
    iDestruct (ticket_registered with "Htable Hticket") as %Hrow.
    destruct (active_descriptor w i Hcanonical Hrow) as [_ ->].
    iPureIntro. exists (visible w). apply view_sampled.
  Qed.

  Lemma refusal_spec :
    ⊢ BufferScope.report_spec (LongBuffer.type_error model) state hold refuse.
  Proof.
    iIntros "!>" (x old w) "Hx [Hw Htable]".
    iApply (run_edit with "Hw []"); [apply SameGraph| |done|done|].
    - apply constant_live. by unfold constants; set_solver.
    - iIntros "Hw _". iExists (emit w Refusal). by iFrame.
  Qed.

  Lemma make_correct : ⊢ make_spec byte_model state hold make.
  Proof.
    iIntros "!>" (data w _) "[Hw Htable]".
    destruct (duplicate_resources data w) as [Hg [Ht Hout]].
    iApply (run_answer γ heap η duplicate data w _ Hg with "Hw").
    - apply constant_live. by destruct (duplicate data w).1.
    - iIntros "Hw Hout". iExists (duplicate data w).2. iFrame.
      unfold registered. rewrite Ht. iFrame. iPureIntro. by apply copy_known.
  Qed.

  Theorem services_ready :
    ⊢ services model state hold simple_flag local_cell local_cell cell row
      reserve reserve request notify refuse make.
  Proof.
    repeat iSplit.
    - by iIntros "!>".
    - by iIntros "!>" ([]).
    - iApply (implement_get γ η κ heap table interface canonical get get_opens).
    - iApply (implement_close γ η κ heap table interface canonical (λ _, BufferScene.finish)
        release_closes).
    - iApply refusal_spec.
    - iApply readable_proxy.
    - iApply make_correct.
  Qed.

  Lemma realize_request : realizable request.
  Proof. exact (realize_get γ η κ heap table interface canonical get get_opens). Qed.

  Lemma realize_notify : realizable notify.
  Proof.
    exact (realize_close γ η κ heap table interface canonical (λ _, BufferScene.finish)
      release_closes).
  Qed.
End Services.
