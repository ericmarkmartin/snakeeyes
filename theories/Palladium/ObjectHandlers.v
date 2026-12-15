From Stdlib Require Import Bool ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Analysis Infer Refinement AbstractCalls ReturnObject ReturnTyping ReturnCalls
  DispatchJoin FrameAnalysis FrameFacts HookOperation ObjectBranch.

Section Handlers.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
  Local Notation model := (runtime_layer (sequence_model limit fault) (hook_action fault) methods).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation post := (tracked_result fault x γ η).
  Local Notation check Γ zs body r := (object_typed model γ δ objects aux Γ zs body (post r)).
  Local Notation row items info := (initial γ η x header family items (known_slot info)).
  Local Notation context ys items info := (receiver_env ys (row items info)).
  Local Notation updated ys items info f :=
    (context ys (next_items f x items) (update_facts mode f info)).
  Local Notation normal f := (negb (always_aborts f) = true).
  Local Notation failed f := (λ e, e = fault ∧ may_raise f = true).

  Lemma object_try ys items info zs i y f alias yes no a b r :
    names (context ys items info) !! i = Some y ->
    can_invoke family f alias = true -> (alias = true -> y = x) ->
    (∀ p, a = Some p -> check (updated ys items info f) zs yes p) ->
    (∀ p, b = Some p -> check (context (fault::ys) items info) zs no p) ->
    object_hook_paths f a b = Some r ->
    check (context ys items info) zs (TryCall (Invoke f) i yes no) r.
  Proof.
    intros Hi Hallow Hreceiver Hyes Hno Hjoin.
    destruct (combined_paths_cover merge_objects delivery_included _ _ _ _ _
      ltac:(intros; split; [apply shape_widens_refl|done]) delivery_merge Hjoin) as [Hnormal Herror].
    eapply return_try with (x := y) (Δ := updated ys items info f)
      (D := λ e, context (e::ys) items info) (N := normal f) (P := failed f);
      [done|by rewrite !receiver_names|done| |done| |].
    - intros token. by eapply object_try_operation.
    - intros Hn. destruct (Hnormal Hn) as (p & Hp & Hshape & Herr).
      by eapply weaken_object; [exact Hshape|exact Herr|apply Hyes].
    - intros e [-> He]. destruct (Herror He) as (p & Hp & Hshape & Herr).
      by eapply weaken_object; [exact Hshape|exact Herr|apply Hno].
  Qed.

  Lemma object_reraise Γ zs i :
    names Γ !! i = Some fault -> check Γ zs (RaiseLocal i) returns_error.
  Proof.
    intros Hi. eapply return_raise; [exact Hi|done| |]; by iIntros.
  Qed.
End Handlers.
