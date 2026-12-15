From Stdlib Require Import ZArith Bool.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Resources Typing Sequences Length Refinement
  ReturnObject ReturnResources ReturnTyping DynamicMethods DispatchPaths FrameAnalysis FrameFacts.

Section Channel.
  Context {Σ : gFunctors} {W Id : Type}.
  Variable Γ : environment Σ W Id.
  Hypothesis nonempty : Γ ≠ [].

  Lemma channel_present : channel_context None Γ ≠ [].
  Proof. by destruct Γ. Qed.

  (* A guard only inspects the base world. Moving it through the
     frame's result channel preserves all linear evidence. *)
  Lemma guard_channel (P : W -> Prop) s :
    evidence (guarded (channel_context None Γ) (λ s, P s.1)) s ⊣⊢
    evidence (channel_context None (guarded Γ P)) s.
  Proof.
    have Hne : guarded Γ P ≠ [] by destruct Γ as [|[x R] rest].
    rewrite (guarded_evidence _ _ _ channel_present) !channel_evidence // guarded_evidence //.
    by rewrite !assoc (comm _ (⌜P _⌝)%I).
  Qed.
End Channel.

Section Split.
  Context {F : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable m : runtime_model (sequence_state Id) Id length_slot F.
  Variable fault x : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable Γ : environment Σ (sequence_state Id) Id.
  Variable zs : list Z.
  Variable body : code (result_call F).
  Variable selected : sequence_state Id -> option length_slot.
  Variable implementations : length_slot -> option (hook * Z).
  Variable branch : length_slot -> environment Σ (sequence_state Id) Id.
  Variable hit : length_slot -> option object_report.
  Variable miss : option object_report.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation post r := (tracked_result fault x γ η r).
  Local Notation check Δ r := (object_typed m γ δ objects aux Δ zs body (post r)).
  Local Notation remaining := (guarded Γ (slot_cases selected implementations [])).
  Local Notation Q r := (object_ensures (post r)).

  Lemma combine_delivery a b w status :
    (Q a w status ⊢ Q (merge_objects a b) w status) ∧
    (Q b w status ⊢ Q (merge_objects a b) w status).
  Proof.
    destruct (merge_shape_sound (delivers_shape a) (delivers_shape b)) as [Ha Hb].
    split; iIntros "H"; iDestruct "H" as (r Hdecode) "H";
      iExists r; iSplit; try done.
    - iApply (weaken_shape with "H"); [done|by simpl; intros ->].
    - iApply (weaken_shape with "H"); [done|by simpl; intros ->; rewrite orb_true_r].
  Qed.

  Theorem dispatch_object_sound keys r :
    Γ ≠ [] -> (∀ k, branch k ≠ []) ->
    (∀ k, names Γ = names (branch k)) ->
    (∀ k w, selected w = Some k -> evidence Γ w -∗ evidence (branch k) w) ->
    covers_table keys implementations ->
    (∀ k a, hit k = Some a -> check (branch k) a) ->
    (∀ a, miss = Some a -> check remaining a) ->
    dispatch_with merge_objects keys hit miss = Some r ->
    check Γ r.
  Proof.
    intros Hne Hbranch Hnames Hsplit Hcover Hhit Hmiss Hresult.
    refine (dispatch_with_sound (return_model m) γ δ (result_heap objects) (result_extra γ aux)
      (channel_context None Γ) zs body (λ s, selected s.1) implementations
      (λ k, channel_context None (branch k)) _ _ _ merge_objects (λ a, Q a)
      hit miss keys r combine_delivery Hcover Hhit _ Hresult).
    - by apply channel_present.
    - intros k. by rewrite !channel_names.
    - intros k w Hk. rewrite !channel_evidence //.
      iIntros "[$ Henv]". by iApply (Hsplit with "Henv").
    - intros a Ha. eapply typed_pre; last exact (Hmiss a Ha).
      split; first by rewrite !guarded_names !channel_names guarded_names.
      intros w. change (evidence (guarded (channel_context None Γ)
        (λ s, slot_cases selected implementations [] s.1)) w ⊢
        evidence (channel_context None remaining) w).
      by rewrite (guard_channel _ Hne).
  Qed.
End Split.
