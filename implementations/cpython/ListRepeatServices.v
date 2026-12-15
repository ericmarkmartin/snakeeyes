From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReservePool
  ReserveHeap MemoryTable MemoryFrame MemoryApi MemoryGC ListResizeFrame ListServices
  ListRegion ListRepeatSlot ListRepeatClear ListRepeatReserve ListRepeatApi
  ListRepeatGrow ListRepeatRuntime.

Section Reserve.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).

  (* The growth branch discharges both calls through the extracted
     CPython wrappers. This leaves the installed allocator callback,
     reserve cells and release policy visible as implementation inputs. *)
  Lemma repeat_growth_reserved env r l check copy :
    rl_resize l = resize_api r -> resize_error r = rl_oom l ->
    (∀ w pool, on_build_error effects AllocationFailed w (selected_error interp pool) w) ->
    resize_entries env r -∗ list_services token o g d r -∗ repeat_bulk l check copy -∗
    repeat_growth_code token reserve effects env r l check copy.
  Proof.
    iIntros (Hapi Hoom Herror) "Hresize Hservice Hbulk".
    iDestruct "Hservice" as (helper xdec dec inc init N tbl)
      "(Hoom & Hreport & Hcode & Hmem & Htable & Hcallback)".
    iFrame "Hresize Hbulk". iSplit; first done. iSplitL "Hmem Htable Hcallback".
    - by iApply (wp_realloc_api with "Hmem Htable Hcallback").
    - iEval (rewrite Hoom) in "Hoom".
      by iApply (repeat_from_reserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ Herror
        with "Hoom Hreport Hcode").
  Qed.

  Lemma repeat_services_reserved env r l c check copy items n :
    rl_resize l = resize_api r -> resize_error r = rl_oom l ->
    signed_blocks token ->
    (∀ w pool, on_build_error effects AllocationFailed w (selected_error interp pool) w) ->
    (∀ y w, on_item_release effects y w w) ->
    resize_entries env r -∗ list_services token o g d r -∗ repeat_bulk l check copy -∗
    repeat_clear_entries token γ η ptr outside resident reserve effects l c -∗
    repeat_services token γ η ptr outside resident reserve effects env r l c check copy items n.
  Proof.
    iIntros (Hapi Hoom Hsigned Herror Hsame) "Hresize Hservice Hbulk Hclear".
    iPoseProof (repeat_growth_reserved _ _ _ _ _ Hapi Hoom Herror
      with "Hresize Hservice Hbulk") as "Hgrowth".
    rewrite /repeat_services /repeat_support. repeat case_decide; try done.
    - by iFrame.
    - by iDestruct "Hgrowth" as "(_ & _ & _ & $ & _)".
    - by iFrame.
  Qed.
End Reserve.
