From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Objects GraphEdit Methods
  PathConversion PathLookup PathEncoding PathGraph PathCodec.
From SnakeEyes.Iris Require Import Contract Effects Ownership OperatorPhase Methods
  RootedOperation GraphTransition GraphEdit GraphAnswer GraphOptional Realization
  PathConversion PathLookup PathDispatch PathEncoding PathCell.

Lemma fetch_edit d w : graph_edit (heap w) (heap (fetch d w).2).
Proof.
  rewrite /fetch. destruct (absent d); [apply SameGraph|apply emitted].
Qed.
Lemma fetch_live d w :
  GraphTransition.available (heap (fetch d w).2) (GraphOptional.owned (fetch d w).1).
Proof.
  rewrite /fetch /get_result. destruct (absent d); first done.
  destruct (Nat.eqb d original); [destruct (policy w)|];
    apply constant_live, list_elem_of_In; vm_compute; repeat first [left; reflexivity | right].
Qed.
Lemma call_live f w : live (heap (body f w).2) (result_id (body f w).1).
Proof.
  rewrite /body /body_result. destruct (Nat.eqb f captured); [destruct (policy w)|];
    apply constant_live, list_elem_of_In; vm_compute; repeat first [left; reflexivity | right].
Qed.
Lemma codec_live w kind input : live (heap w) (result_id (result kind input)).
Proof.
  rewrite /result. destruct kind; repeat case_bool_decide;
    apply constant_live, list_elem_of_In; vm_compute; repeat first [left; reflexivity | right].
Qed.

Section Implementation.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation state := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation answer := (graph_answer γ heap η).
  Local Notation value := (api_result nat nat).

  Definition retain : binding Σ nat value := answer (λ x w, (Returned x,w)).
  Definition get d := optional_answer γ heap η (λ _ : nat, fetch d).
  Definition lookup := lookup_entry attrs state get.
  Definition call := answer body.
  Definition drop := edit_step γ heap η
    (λ x w err, (tt,free x err w,err)) (@Some nat) (λ _, None).

  (* The descriptor getter may already have raised. Reporting a missing
     method consumes that indicator and creates a new exception root. *)
  Definition diagnose why w err :=
    (Raised (Value:=nat) (diagnostic why),emit w (Report why err),Some (diagnostic why)).
  Definition fail := edit_step γ heap η diagnose (λ _, None) (λ _, None).
  Definition core := Services retain lookup call drop fail.
  Definition codec kind := answer (λ a : nat * text, work kind a.2).

  Lemma retain_ok : ⊢ rooted_operation state hold succeed retain.
  Proof.
    apply implement_answer. intros x w Hx. split; first apply SameGraph. done.
  Qed.

  Lemma get_ok : ⊢ captures attrs absent state hold get.
  Proof.
    iIntros "!>" (d x w _) "Hx Hw".
    iApply (run_optional γ heap η (λ _ : nat, fetch d) x w _
      (fetch_edit _ _) (fetch_live _ _) with "Hw").
    iIntros "Hw Hout". iExists (fetch d w).2. iFrame. iPureIntro. by apply fetch_exact.
  Qed.

  Lemma call_ok : ⊢ rooted_operation state hold (invoke model) call.
  Proof.
    apply implement_answer. intros f w H. split; first apply emitted.
    split; [apply call_live|done].
  Qed.

  Lemma drop_ok : ⊢ drops model state hold core.
  Proof.
    iIntros "!>" (x err w) "Hx Hw".
    iApply (run_preserving γ heap η (λ x w err, (tt,free x err w,err))
      (@Some nat) (λ _, None) x w err _ with "Hw Hx"); [apply emitted|done|done|].
    iIntros "Hw _". iExists (free x err w). by iFrame.
  Qed.

  Lemma fail_ok : ⊢ complaints model state core.
  Proof.
    iIntros "!>" (why old w) "Hw".
    iApply (run_edit γ heap η diagnose (λ _, None) (λ _, None) why w old _
      with "Hw []"); [apply emitted| |done|done|].
    - destruct why; apply constant_live, list_elem_of_In; vm_compute; repeat first [left; reflexivity | right].
    - iIntros "Hw _". iExists (emit w (Report why old)). iFrame.
      iPureIntro. by exists (diagnostic why).
  Qed.

  Theorem services_ok : ⊢ services model state hold core.
  Proof.
    iIntros "!>". iSplitL; first iApply retain_ok.
    iSplitL; first by iApply implement_lookup; iApply get_ok.
    iSplitL; first iApply call_ok. iSplitL; [iApply drop_ok|iApply fail_ok].
  Qed.

  Lemma codec_ok kind : ⊢ codec_spec model kind state hold (codec kind).
  Proof.
    iIntros "!>" (x source data w [Hother Hv]) "Hx Hw".
    iApply (run_answer γ heap η (λ a : nat * text, work kind a.2) (x,data) w _
      (emitted w (Transcode kind)) (codec_live _ _ _) with "Hw").
    iIntros "Hw Hout". iExists (work kind data w).2. iFrame.
    iPureIntro. by apply (work_exact _ _ _ _ _ Hother Hv).
  Qed.

  Lemma core_available : PathDispatch.available core.
  Proof.
    split; first apply realize_answer.
    split; first exact (realize_lookup attrs state get (λ d, realize_optional γ heap η (λ _ : nat, fetch d))).
    split; first apply realize_answer. split; apply realize_edit.
  Qed.
End Implementation.
