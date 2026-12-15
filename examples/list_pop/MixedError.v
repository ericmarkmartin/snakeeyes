From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Slices Length Effects.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Size.
From SnakeEyes.CPython Require Import ReservePool ListRuntime NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRegion.
From SnakeEyes.Palladium Require Import Language ListPop PopPosition PopPositionCases
  ErrorMapping MeasuredUpdate.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds Operation Hit Protected UseResult
  MeasuredMethod CPythonSlice Fallible ReserveModel ResizeTrace ResizeMethod.
From SnakeEyes.CPython Require Import SizeDispatch.
From SnakeEyes.Examples.ListPop Require Import Observation SelfMeasurement RejectedLength
  Rejection ResizeCall.

Section Mixed.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Variable effects : sequence_effects Id loc.
  Variable base : slice_model (sequence_world Id) Id loc.
  Variable identify : sequence_world Id -> loc -> Id.
  Variable exception : sequence_world Id -> Id -> Prop.
  Variable fn : addr.

  Local Notation program := (hit_program token γ η ptr outside resident o g d t interp cls mt effects).

  Section Selected.
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable n : Z.
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (pop_index (length items) n).
  Local Notation changed := (changed_world x header pre post w).
  Local Notation protected := (protected_effects outside effects).
  Local Notation model := (reserve_slices interp protected base).
  Local Notation release := (λ z (_ : option loc), on_item_release protected z).
  Variable class : Id.
  Local Notation lookup := (reject_lookup class fn).
  Local Notation machine :=
    (measured_method model release lookup no_missing (reject_call interp) identify exception).
  Local Notation run := (measurement_run machine n n x w).
  Local Notation observed := (observed_row token γ η ptr outside resident reserve).

  (* The same sentinel and exception class occur on both paths. They
     differ in the committed row and the number of machine steps. *)
  Definition mixed_result p v : iProp Σ :=
    (receiver p x ∗ ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗
      ∃ pool, let e := selected_error interp pool in
       (⌜run 3 (Raised (identify w e)) w⌝ ∗ observed w x header items (Some e)) ∨
       (⌜run 6 (Raised (identify changed e)) changed⌝ ∗
        observed changed x header (pre ++ post) (Some e)))%I.

  Theorem wp_mixed_error client pop measure dec env table p iv :
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (0 < outside y)%nat -> payloads w !! x = Some (header, Published ListPayload items) ->
    i = Z.of_nat (length pre) ->
    (∃ hd xs, payloads changed !! y = Some (hd, Published ListPayload xs) ∧
      sequence_class hd = class) ->
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    program pop dec -∗ reject_entries o g d env measure fn -∗
    methods SeqMethods (ptr class) table -∗ method SeqMethods table (Some fn) -∗
    receiver p x -∗ runtime w None -∗ WP call_index client p iv {{ mixed_result p }}.
  Proof.
    iIntros (Hsigned Hsame Hpos Hrow Hindex Htarget Hi)
      "Hclient Hprog Hentries Hmethods Hfn Hp Hw".
    have Hslot : lookup changed y = Some fn.
    { destruct Htarget as (hd & xs & Hy & <-).
      by rewrite /reject_lookup /class_slot Hy decide_True. }
    iPoseProof (measure_reject_on token γ η ptr outside resident o g d t interp cls mt
      env table fn measure class (popped y w changed) w with "Hentries Hmethods Hfn")
      as "Hmeasure".
    { by intros z mid (_ & [= ->] & ->). }
    iPoseProof (wp_resize_call token γ η ptr outside resident o g d t interp cls mt
      effects base x y pre post header w n identify exception lookup no_missing (reject_call interp)
      fn client pop measure dec p iv Hsigned Hsame Hpos Hrow Hindex Hslot Hi
      with "Hclient Hprog Hmeasure Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [H|H]]".
    - iDestruct "H" as (pool) "($ & Hrun & Hw)".
      iExists pool. iLeft. iFrame "Hrun". by iApply (observe_row with "Hw").
    - iDestruct "H" as (out after Hv (pool & -> & ->)) "[Hrun Hw]".
      iSplit; first done. iExists pool. iRight. iFrame "Hrun".
      iApply (observe_row with "Hw"). by rewrite /changed_world /put_payload /= lookup_insert_eq.
  Qed.
  End Selected.

  (* The exact call used by check_same_error in the native probe. *)
  Corollary wp_same_error x b header w client pop measure dec env table p iv :
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (0 < outside x)%nat -> payloads w !! x = Some (header, Published ListPayload [x;b]) ->
    val_to_Z iv ssize_t = Some (-2)%Z ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    program pop dec -∗ reject_entries o g d env measure fn -∗
    methods SeqMethods (ptr (sequence_class header)) table -∗
    method SeqMethods table (Some fn) -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ mixed_result x x [] [b] header w (-2)%Z
      (sequence_class header) p }}.
  Proof.
    intros Hsigned Hsame Hpos Hrow Hi.
    apply (wp_mixed_error x x [] [b] header w (-2)%Z (sequence_class header)
      client pop measure dec env table p iv Hsigned Hsame Hpos Hrow eq_refl); last done.
    exists header, [b]. by rewrite /changed_world /put_payload /= lookup_insert_eq.
  Qed.
End Mixed.
