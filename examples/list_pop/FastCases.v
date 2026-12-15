From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.Runtime Require Import Slices.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReservePool ListRuntime ListAllocation ListLength SizeDispatch
  NoMemoryGuard GCTrackFrame ReserveState ReserveHeap.
From SnakeEyes.Palladium Require Import MeasuredUpdate.
From SnakeEyes.Examples.ListPop Require Import Protected DeleteTail SelfMeasurement BuiltIn RejectedLength
  Rejection CommittedError MeasuredMethod CommittedRun AppendSlot CommittedAppend FastRead FastPosition.

Section Paths.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects Id loc.
  Variable x a b : Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Local Notation first := (pop_self x a b header w).
  Local Notation release :=
    (λ y (_ : option loc), on_item_release (protected_effects outside effects) y).
  Variable model : slice_model (sequence_world Id) Id loc.
  Variable fn : addr.
  Variable identify : sequence_world Id -> loc -> Id.
  Variable exception : sequence_world Id -> Id -> Prop.
  Local Notation short := (shortened x a b header w).
  Local Notation selected := (class_slot (sequence_class header) fn).
  Local Notation machine invoke :=
    (measured_method model release selected SelfMeasurement.no_missing invoke identify exception).

  Hypothesis Hfixed : fixed_blocks token 32.
  Hypothesis Houtside : (0 < outside x)%nat.
  Hypothesis Hsame : ∀ s, on_item_release effects x s s.
  Hypothesis Hrow : payloads w !! x = Some (header, Published ListPayload [a;b;x]).
  Hypothesis Hmodel : arrays model = storage_arrays effects.
  Hypothesis Hedge : Slices.cleanup model [x] short short.

  Local Lemma keep_three : keep_position 4%Z 3.
  Proof. done. Qed.

  Local Notation tail_call r :=
    (wp_position_measure token γ η ptr outside resident r effects x x [a;b] []
      header w 4%Z (-1)%Z Hfixed keep_three Hrow eq_refl fn (sequence_class header)).

  (* The original caller physically removes its own reference from the
     row. A builtin length observes two remaining cells. *)
  Theorem wp_fast_size client measure env helpers table p iv :
    val_to_Z iv ssize_t = Some (-1)%Z ->
    generated_calls client measure -∗ list_length_entries env helpers measure fn -∗
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v,
      committed_size token γ η ptr outside resident reserve x a b header w p v ∗
      ⌜measurement_run (machine builtin_list) (-1)%Z (-1)%Z x w 6 (Returned 2%Z) short⌝ }}.
  Proof.
    iIntros (Hi) "Hcalls Hentries Hmethods Hmethod Hp Hw".
    iApply (record_committed_size token γ η ptr outside resident effects x a b header w
      model fn identify exception Hrow Hmodel Hedge (Hsame short) reserve client p iv with "Hw").
    iIntros "Hw".
    iPoseProof (measure_stored token γ η ptr outside resident reserve env helpers measure
      table fn (sequence_class header) first w with "Hentries Hmethods Hmethod") as "Hmeasure".
    { intros y mid (_ & [= ->] & ->). exists header, [a;b].
      by rewrite /shortened /put_payload /= lookup_insert decide_True. }
    iPoseProof (tail_call reserve builtin_list client measure p iv Houtside Hsame Hi
      with "Hcalls Hmeasure Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    by iApply (size_after_commit token γ η ptr outside resident reserve effects x a b header w
      fn p v Houtside with "Hp H").
  Qed.

  (* An override appends self again via the generated C API client. *)
  Theorem wp_fast_append client measure env table append appenv p iv :
    val_to_Z iv ssize_t = Some (-1)%Z ->
    generated_calls client measure -∗ reentrant_entries env measure fn append appenv -∗
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ reentrant_result token γ η ptr outside resident reserve
      effects x a b header w model fn identify exception p }}.
  Proof.
    iIntros (Hi) "Hcalls Hentries Hmethods Hmethod Hp Hw".
    iApply (record_committed_append token γ η ptr outside resident reserve effects x a b header w
      model fn identify exception client p iv Houtside (Hsame w) Hrow Hmodel Hedge with "Hw").
    iIntros "Hw".
    iPoseProof (measure_append token γ η ptr outside resident reserve effects
      x a b header w env table fn measure append appenv Hfixed
      with "Hentries Hmethods Hmethod") as "Hmeasure".
    by iApply (tail_call reserve (append_seven effects) client measure p iv Houtside Hsame Hi
      with "Hcalls Hmeasure Hp Hw").
  Qed.

  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation pool := (reserve_heap o c d t interp cls mt).
  Local Notation state := (list_runtime token γ η ptr outside resident pool).

  (* Raising from the slot leaves the committed row intact. Both the
     physical pending pointer and its logical identity survive cleanup. *)
  Theorem wp_fast_error client measure env table p iv :
    val_to_Z iv ssize_t = Some (-1)%Z ->
    generated_calls client measure -∗ reject_entries o c d env measure fn -∗
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗ receiver p x -∗ state w None -∗
    WP call_index client p iv {{ recorded_error token γ η ptr outside resident
      o c d t interp cls mt effects x a b header w model fn identify exception p }}.
  Proof.
    iIntros (Hi) "Hcalls Hentries Hmethods Hmethod Hp Hw".
    iApply (record_committed_error token γ η ptr outside resident o c d t interp cls mt
      effects x a b header w model fn identify exception Hrow Hmodel Hedge (Hsame short)
      client p iv with "Hw"). iIntros "Hw".
    iPoseProof (measure_rejected token γ η ptr outside resident o c d t interp cls mt
      x a b header w env table fn measure with "Hentries Hmethods Hmethod") as "Hmeasure".
    iPoseProof (tail_call pool (reject_call interp) client measure p iv Houtside Hsame Hi
      with "Hcalls Hmeasure Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    by iApply (error_after_commit token γ η ptr outside resident o c d t interp cls mt
      effects x a b header w fn p v Houtside with "Hp H").
  Qed.
End Paths.
