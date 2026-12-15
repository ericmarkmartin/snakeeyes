From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
Require SnakeEyes.Runtime.Effects.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Items ReturnObject ReturnResources ReturnTyping ReturnCalls GuardedAction.
From iris.program_logic Require Import adequacy.

(* An item read either fails before the update or creates a second root.
   The callback sees that root in the local frame, even when y = x.
   It may remove the payload edge without invalidating the return.
   A failed update has to restore the original payload. *)
Definition read_update_return {F} (n : Z) (f : F) : code (result_call F) :=
  BindItem 0 n (Call (Invoke f) 1 (ReturnObject 0)).

Definition after_update {Id} (before changed : list Id) (out : api_result Id Id) :=
  match out with Returned _ => changed | Raised _ => before end.

Section Update.
  Context {Slot F : Type} `{Countable Id}.
  Variable active : runtime_model (sequence_state Id) Id Slot F.
  Variable fault x : Id.
  Variable header : sequence_header Id.
  Variable before changed : list Id.
  Variable n : Z.
  Variable accepts : api_result Id Id -> Prop.
  Local Notation payload out := (Published ListPayload (after_update before changed out)).
  Local Notation cls := (sequence_class header).
  Implicit Types (w : sequence_state Id) (out : api_result Id Id) (k : option length_slot).

  Definition update_exit_with slot w out :=
    accepts out ∧
    payloads (storage w) !! x = Some (header,payload out) ∧
    object_at (objects w) x (sequence_record header (payload out)) ∧
    slots w !! cls = Some slot.

  Definition update_exit := update_exit_with StoredLength.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation frame y items k := (loaded γ η y x header ListPayload items k).

  Definition update_post k w out : iProp Σ :=
    (⌜accepts out⌝ ∗ published γ η x 1 header ListPayload (after_update before changed out) ∗
      ⌜slot_evidence w cls k⌝)%I.

  Lemma update_post_with slot w out :
    graph_runtime objects γ id aux w (pending_error out) -∗
    update_post (Some slot) w out -∗ ⌜update_exit_with slot w out⌝.
  Proof.
    iIntros "Hw (%Hout & Hpub & %Hslot)".
    iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
    iDestruct "Hs" as "[%Hok _]". iPureIntro. split; first done. split; first done.
    split; [by apply Hok|done].
  Qed.

  Lemma update_post_exit w out :
    graph_runtime objects γ id aux w (pending_error out) -∗
    update_post (Some StoredLength) w out -∗ ⌜update_exit w out⌝.
  Proof. apply update_post_with. Qed.

  Context `{!ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.

  (* The instruction can contain a relative index. Its resolved position
     is established from the owned payload, independently of lookup
     or any scalar __len__ method. *)
  Lemma read_update_at δ k requested f :
    (∀ y w, payloads (storage w) !! y = Some (header,Published ListPayload before) ->
       ∀ out after, read_payload active requested y w out after <-> item_action fault n y w out after) ->
    accepts (item_result fault before n) ->
    (∀ y token, at_index before n = Some y ->
      operation_typed γ token objects aux (invoke_callback active f) (frame y before k) x
        (call_post (frame y changed k) (on_raise (update_post k)))) ->
    object_typed active γ δ objects aux
      (initial γ η x header ListPayload before k) [] (read_update_return requested f) (update_post k).
  Proof.
    intros Hread Haccept Hupdate.
    eapply return_item with (x := x) (D := λ y, frame y before k)
      (P := λ y, at_index before n = Some y); [done| |done|].
    - eapply (operation_on (λ y w, payloads (storage w) !! y =
        Some (header,Published ListPayload before)) γ objects aux (item_action fault n)).
      + by apply agrees_on.
      + iIntros (w) "_ Hw Henv".
        iEval (rewrite /evidence /initial big_sepL_singleton /= /sequence_type) in "Henv".
        iDestruct "Henv" as "[Hpub _]". iDestruct (observe_sequence with "Hw Hpub") as %[_ Hrow].
        done.
      + intros token. apply (item_operation (maximum active)). intros Hmiss w.
        rewrite /item_result Hmiss in Haccept.
        rewrite /evidence /initial big_sepL_singleton /= /sequence_type /on_raise /update_post.
        by iIntros "$".
    - intros y Hy. eapply return_call with (x := x)
        (Δ := frame y changed k); [done|done|by intros token; apply Hupdate|].
      apply type_return_object with (x := y); first done. intros w.
      rewrite /item_result Hy in Haccept. rewrite loaded_evidence /update_post. by iIntros "$".
  Qed.

  Lemma read_update_typed δ k f :
    read_payload active n = item_action fault n -> accepts (item_result fault before n) ->
    (∀ y token, at_index before n = Some y ->
      operation_typed γ token objects aux (invoke_callback active f) (frame y before k) x
        (call_post (frame y changed k) (on_raise (update_post k)))) ->
    object_typed active γ δ objects aux
      (initial γ η x header ListPayload before k) [] (read_update_return n f) (update_post k).
  Proof.
    intros Hread. apply read_update_at. intros y w _ out after. by rewrite Hread.
  Qed.
End Update.

Section Steps.
  Context `{Countable Id}.
  Context {Slot F : Type}.
  Variable model : runtime_model (sequence_state Id) Id Slot F.
  Variable f : F.
  Variable fault x : Id.
  Variable w : sequence_state Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Hypothesis Hrow : payloads (storage w) !! x = Some (header,Published ListPayload items).
  Hypothesis Hread : read_payload model n = item_action fault n.
  Local Notation lang := (palladium (return_model model)).
  Local Notation start := (([Running [x] (read_update_return n f)], ((w,None),None))).

  Lemma read_update_steps_at y out after count final :
    read_payload model n x w (Returned y) w ->
    invoke_callback model f x w out after ->
    nsteps (Λ := lang) count
      ([resume [y;x] [] (ReturnObject 0) out], ((after,None),Effects.pending out)) [] final ->
    nsteps (Λ := lang) (S (S count)) start [] final.
  Proof.
    intros Hhit Hupdate Hfinal.
    eapply (nsteps_l (Λ := lang) _
      _ ([Running [y;x] (Call (Invoke f) 1 (ReturnObject 0))],((w,None),None)) _ [] []).
    - eapply (step_atomic (Λ := lang) _ _ _ _ [] [] []); try done.
      split; first done. split; first done.
      eapply BindItemStep with (x := x) (r := Returned y) (after := (w,None)); first done.
      split; first done. split; last done. exact Hhit.
    - eapply (nsteps_l (Λ := lang) _
        _ ([resume [y;x] [] (ReturnObject 0) out],((after,None),Effects.pending out)) _ [] []).
      + eapply (step_atomic (Λ := lang) _ _ _ _ [] [] []); try done.
        split; first done. split; first done.
        eapply CallStep with (x := x) (r := out)
          (after := (after,None)); first done.
        split; first done. split; last done. exact Hupdate.
      + exact Hfinal.
  Qed.

  Lemma read_update_steps y out after count final :
    at_index items n = Some y ->
    invoke_callback model f x w out after ->
    nsteps (Λ := lang) count
      ([resume [y;x] [] (ReturnObject 0) out], ((after,None),Effects.pending out)) [] final ->
    nsteps (Λ := lang) (S (S count)) start [] final.
  Proof.
    intros Hhit. eapply read_update_steps_at.
    rewrite Hread. apply (item_exact _ _ _ _ _ _ _ _ _ Hrow). by rewrite /item_result Hhit.
  Qed.

  Lemma read_update_hit y after :
    at_index items n = Some y ->
    invoke_callback model f x w (Returned tt) after ->
    nsteps (Λ := lang) 4 start []
      ([Finished (Returned 0%Z)], ((after,Some y),None)).
  Proof.
    intros Hhit Hupdate. eapply read_update_steps; [exact Hhit|exact Hupdate|].
    by apply return_object_steps.
  Qed.

  Lemma read_update_failed y e after :
    at_index items n = Some y ->
    invoke_callback model f x w (Raised e) after ->
    nsteps (Λ := lang) 2 start [] ([Finished (Raised e)], ((after,None),Some e)).
  Proof.
    intros Hhit Hupdate. eapply read_update_steps; [exact Hhit|exact Hupdate|by constructor].
  Qed.

  Lemma read_update_miss_at :
    read_payload model n x w (Raised fault) w ->
    nsteps (Λ := lang) 1 start [] ([Finished (Raised fault)], ((w,None),Some fault)).
  Proof.
    intros Hmiss. eapply (nsteps_l (Λ := lang) _
      _ ([Finished (Raised fault)], ((w,None),Some fault)) _ [] []); last constructor.
    eapply (step_atomic (Λ := lang) _ _ _ _ [] [] []); try done.
    split; first done. split; first done.
    eapply BindItemStep with (x := x) (r := Raised fault) (after := (w,None)); first done.
    split; first done. split; last done. exact Hmiss.
  Qed.

  Lemma read_update_miss :
    at_index items n = None ->
    nsteps (Λ := lang) 1 start [] ([Finished (Raised fault)], ((w,None),Some fault)).
  Proof.
    intros Hmiss. apply read_update_miss_at.
    rewrite Hread. apply (item_exact _ _ _ _ _ _ _ _ _ Hrow). by rewrite /item_result Hmiss.
  Qed.
End Steps.
