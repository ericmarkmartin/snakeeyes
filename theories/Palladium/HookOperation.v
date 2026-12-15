From Stdlib Require Import Bool ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Analysis Infer Refinement FrameAnalysis FrameFacts AbstractCalls.

Section Independent.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation aux := (sequence_extra fault γ η).

  (* These callbacks accept any live receiver. Only the indicator can
     change and the error is always the reserved object. *)
  Lemma independent_operation Γ f y :
    independent_hook f = true ->
    operation_typed γ δ objects aux (hook_action fault f) Γ y
      (try_post Γ (λ e, (e,unknown)::Γ) (negb (always_aborts f) = true)
        (λ e, e = fault ∧ may_raise f = true)).
  Proof.
    intros Hind. apply typed_by_update. iIntros (w) "Hy Hw Henv".
    iAssert (⌜live (objects w) y⌝)%I as %Hlive.
    { iDestruct "Hw" as "[Hg _]". iDestruct "Hg" as (rs) "[Hs _]".
      by iApply (root_live with "Hs Hy"). }
    iSplit.
    { iPureIntro. destruct f; try discriminate.
      - by exists (Returned tt), w.
      - by exists (Raised fault), w.
      - by exists (Returned tt), w.
      - exists (Returned tt), w. split; [by left|done]. }
    iIntros (out after Hstep).
    have Hcases : after = w ∧
        ((out = Returned tt ∧ negb (always_aborts f) = true) ∨
         (out = Raised fault ∧ may_raise f = true)).
    { destruct f; try discriminate; simpl in *; intuition congruence. }
    destruct Hcases as [-> [[-> Hnormal]|[-> Herror]]].
    - iModIntro. by iFrame.
    - iMod (raise_fault with "Hw") as "Hw". iModIntro. iFrame "Hy Hw".
      rewrite /try_post /evidence big_sepL_cons /= left_id. by iFrame.
  Qed.

  Lemma passive_call Γ f y Q :
    passive f = true ->
    operation_typed γ δ objects aux (hook_action fault f) Γ y (call_post Γ Q).
  Proof.
    intros Hpass. have Hind : independent_hook f = true by destruct f.
    eapply operation_evidence; [by apply independent_operation|done|].
    intros w [[]|e]; first by iIntros "[_ $]".
    iIntros "[%Herr _]". destruct Herr as [_ Hraise]. by destruct f.
  Qed.
End Independent.

Section Receiver.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation row items info := (initial γ η x header family items (known_slot info)).
  Local Notation context ys items info := (receiver_env ys (row items info)).
  Local Notation updated ys items info f :=
    (context ys (next_items f x items) (update_facts mode f info)).
  Local Notation normal f := (negb (always_aborts f) = true).
  Local Notation failed f := (λ e, e = fault ∧ may_raise f = true).

  (* The sequence model leaves its payload intact on failure. This
     fact depends on the particular hooks checked here. *)
  Lemma object_try_operation token ys items info f y alias :
    can_invoke family f alias = true -> (alias = true -> y = x) ->
    operation_typed γ token objects aux (hook_action fault f) (context ys items info) y
      (try_post (updated ys items info f) (λ e, context (e::ys) items info) (normal f) (failed f)).
  Proof.
    rewrite /can_invoke. intros Hallow Hreceiver.
    destruct (independent_hook f) eqn:Hind.
    - have Hupdate : update_facts mode f info = info by destruct f, mode, info.
      have Hsame : next_items f x items = items by destruct f.
      rewrite Hupdate Hsame. by apply independent_operation.
    - simpl in Hallow. apply andb_true_iff in Hallow as [Hb Hf]. rewrite (Hreceiver Hb).
      eapply operation_evidence.
      + exact (try_abstract limit fault γ η token x header mode f 0 family items info Hf).
      + intros w. by rewrite receiver_evidence.
      + intros w [[]|e]; rewrite /try_post receiver_evidence; first done.
        by rewrite /evidence big_sepL_cons /= left_id.
  Qed.

End Receiver.
