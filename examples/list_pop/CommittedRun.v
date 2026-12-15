From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListRows SizeDispatch.
From SnakeEyes.Runtime Require Import Length Effects Slices.
From SnakeEyes.Palladium Require Import Language UpdateTrace ErrorMapping ForeignMeasurement MeasuredUpdate.
From SnakeEyes.CAPI Require Import Indexed Unary Size Reference.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReserveHeap.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds DeleteTail Observation RejectedLength
  Operation Method Protected SelfMeasurement Rejection CommittedError MeasuredMethod BuiltIn.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o c d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Variable effects : sequence_effects Id loc.
  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation short := (shortened x a b header w).
  Local Notation release :=
    (λ y (_ : option loc), on_item_release (protected_effects outside effects) y).
  Variable model : slice_model (sequence_world Id) Id loc.
  Variable fn : addr.
  Variable identify : sequence_world Id -> loc -> Id.
  Variable exception : sequence_world Id -> Id -> Prop.
  Local Notation selected := (class_slot (sequence_class header) fn).
  Local Notation machine invoke :=
    (measured_method model release selected no_missing invoke identify exception).
  Local Notation run invoke :=
    (measurement_run (machine invoke) (-1)%Z (-1)%Z x w 6).

  Hypothesis Hrow : payloads w !! x = Some (header, Published ListPayload [a;b;x]).
  Hypothesis Hmodel : arrays model = storage_arrays effects.
  Hypothesis Hedge : Slices.cleanup model [x] short short.
  Hypothesis Hstable : on_item_release effects x short short.

  (* Successful deletion and delivery to the caller take five steps.
     The sixth is the slot call, on either normal or exceptional exit. *)
  Lemma committed_run_to invoke out after :
    items_live w [a;b] ->
    invoke fn x short out after ->
    on_item_release effects x after after ->
    run invoke (length_result (identify_result identify after out)) after.
  Proof.
    intros Hitems Hinvoke Hrelease.
    eapply (observe_release identify (max_int ssize_t) selected no_missing invoke
      (delete_selected model release) (read_selected model) exception release
      (-1)%Z (-1)%Z x w 6 out after after).
    exists 4%nat, (Returned x), short. split; last first.
    { split; first done. split.
      - eapply Dispatch; first apply shortened_slot. done.
      - split; done. }
    have Hcontents : contents (arrays model) ListPayload w x = Some [a;b;x].
    { by rewrite Hmodel /storage_arrays /storage_contents /= Hrow. }
    apply (selected_trace model release x (-1)%Z w [a;b;x] Hcontents).
    eapply UpdateReturned with (mid := w).
    - exists [a;b;x]. split; first done. by constructor.
    - exists short. split; last done.
      eapply Spliced with (ys := []) (mid := w) (xs := [a;b;x]) (installed := short);
        [done|done| |exact Hedge].
      rewrite Hmodel. split.
      + by exists header, [a;b;x].
      + apply shortened_items.
  Qed.

  Lemma committed_run invoke out :
    items_live w [a;b] ->
    invoke fn x short out short ->
    run invoke (length_result (identify_result identify short out)) short.
  Proof. intros Hitems Hcall. by apply committed_run_to. Qed.

  Lemma prefix_live (pool : reserve_world -> option loc -> iProp Σ) :
    list_runtime token γ η ptr outside resident pool w None -∗ ⌜items_live w [a;b]⌝.
  Proof.
    iIntros "Hw". iDestruct "Hw" as (roots current _)
      "((%Hconsistent & Hstore & _) & _)".
    iDestruct (store_closed with "Hstore") as %Hclosed.
    have Hlive := published_items_live _ _ _ _ _ Hclosed (Hconsistent _ _ _ Hrow).
    iPureIntro. intros y Hy. apply Hlive. change (y ∈ [a;b] ++ [x])%list.
    by apply elem_of_app; left.
  Qed.

  Theorem record_committed_size pool client p iv :
    let state := list_runtime token γ η ptr outside resident pool in
    let result := committed_size token γ η ptr outside resident pool x a b header w p in
    state w None -∗
    (state w None -∗ WP call_index client p iv {{ result }}) -∗
    WP call_index client p iv {{ v, result v ∗ ⌜run builtin_list (Returned 2%Z) short⌝ }}.
  Proof.
    intros state result. iIntros "Hw Hcall".
    iDestruct (prefix_live with "Hw") as %Hitems.
    iApply (wp_wand with "(Hcall Hw)"). iIntros (v) "$".
    destruct (two_items x a b header w) as (n & Hview & Hlen).
    iPureIntro. rewrite -Hlen. apply (committed_run builtin_list (Returned n) Hitems).
    by exists n.
  Qed.

  Definition recorded_error p v : iProp Σ :=
    (receiver p x ∗ ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗
      ∃ pool, ⌜run (reject_call interp) (Raised (identify short (selected_error interp pool))) short⌝ ∗
        observed_row token γ η ptr outside resident reserve short x header [a;b]
          (Some (selected_error interp pool)))%I.

  (* Apply this rule to wp_committed_error. The input heap supplies
     liveness of the retained prefix, and the output provides the error
     handle and the two physical pointers for that same prefix. *)
  Theorem record_committed_error client p iv :
    runtime w None -∗
    (runtime w None -∗
      WP call_index client p iv {{ committed_error token γ η ptr outside resident
        o c d t interp cls mt x a b header w p }}) -∗
    WP call_index client p iv {{ recorded_error p }}.
  Proof.
    iIntros "Hw Hcall". iDestruct (prefix_live with "Hw") as %Hitems.
    iApply (wp_wand with "(Hcall Hw)"). iIntros (v) "($ & $ & Hrow)".
    iDestruct "Hrow" as (pool) "Hrow". iExists pool. iFrame "Hrow".
    iPureIntro. apply (committed_run (reject_call interp) (Raised (selected_error interp pool)) Hitems).
    by exists pool.
  Qed.
End Linked.
