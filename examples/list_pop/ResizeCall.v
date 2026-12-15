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

Section Measured.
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
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable n : Z.
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (pop_index (length items) n).
  Local Notation changed := (changed_world x header pre post w).
  Local Notation owned := (tested_reference γ ptr).
  Local Notation protected := (protected_effects outside effects).
  Local Notation model := (reserve_slices interp protected base).
  Local Notation release := (λ z (_ : option loc), on_item_release protected z).
  Local Notation program := (hit_program token γ η ptr outside resident o g d t interp cls mt effects).
  Variable identify : sequence_world Id -> loc -> Id.
  Variable exception : sequence_world Id -> Id -> Prop.
  Context {Slot : Type}.
  Variable lookup : sequence_world Id -> Id -> option Slot.
  Variable missing : Id -> sequence_world Id -> loc -> sequence_world Id -> Prop.
  Variable invoke : Slot -> Id -> effect (sequence_world Id) (length_value (max_int ssize_t)) loc.
  Variable fn : Slot.
  Local Notation machine := (measured_method model release lookup missing invoke identify exception).
  Local Notation run := (measurement_run machine n n x w).

  (* Keep the concrete exception pointer, the physical world and the
     Palladium trace together. A rollback skips measurement, whereas
     the method itself can have arbitrary effects after commitment. *)
  Definition observed_call p v : iProp Σ :=
    (receiver p x ∗
      ((∃ pool, let e := selected_error interp pool in
        ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗
        ⌜run 3 (Raised (identify w e)) w⌝ ∗ runtime w (Some e)) ∨
       (∃ out after, ⌜size_encoding v out⌝ ∗ ⌜invoke fn y changed out after⌝ ∗
        ⌜run 6 (length_result (identify_result identify after out)) after⌝ ∗
        runtime after (Effects.pending out))))%I.

  Theorem wp_resize_call client pop measure dec p iv :
    signed_blocks token -> (∀ z s, on_item_release effects z s s) ->
    (0 < outside y)%nat -> payloads w !! x = Some (header, Published ListPayload items) ->
    i = Z.of_nat (length pre) -> lookup changed y = Some fn ->
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    program pop dec -∗
    measure_on runtime owned lookup missing invoke (popped y w changed) w measure -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ observed_call p }}.
  Proof.
    iIntros (Hsigned Hsame Hpositive Hrow Hindex Hslot Hi) "Hclient Hprog Hmeasure Hp Hw".
    iPoseProof (protect_hit_program with "Hprog") as "Hprog".
    have Hstable : ∀ before after, on_item_release protected y before after -> after = before
      by intros before after [_ Hrelease]; apply Hrelease.
    have Hprofile : deletion_profile token interp protected model.
    { apply reserve_profile; first done. intros z s. split; first by apply Hsame. done. }
    have Hitems : storage_contents ListPayload w x = Some items
      by rewrite /storage_contents Hrow /= initialized_full.
    have Hhit : at_index items i = Some y by rewrite Hindex position_index.
    iPoseProof (wp_fallible_length token γ η ptr outside resident o g d t interp cls mt
      protected model Hprofile n x y items w Hitems Hhit lookup missing invoke identify exception
      client pop measure dec p iv Hi with "Hclient Hprog [Hmeasure] Hp Hw") as "H".
    { iIntros (h z mid Hfirst) "Hz Hw".
      destruct (reached_selected interp protected base x y pre post header w n Hrow Hstable
        Hindex z mid Hfirst) as [-> ->].
      by iApply ("Hmeasure" with "[//] Hz Hw"). }
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after steps seen Hv Htrace Hrun) "Hw".
    destruct (measure_position interp protected base x y pre post header w n
      Hrow Hstable Hindex lookup missing invoke fn steps out seen after Hslot Htrace)
      as [(pool & Hsteps & Hout & Hseen & Hafter)|(Hsteps & Hinvoke & Hafter)].
    - subst steps out seen after. iLeft. iExists pool. by iFrame.
    - subst steps after. iRight. iExists out, seen. by iFrame.
  Qed.
End Measured.
