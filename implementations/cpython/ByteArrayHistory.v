From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReserveHeap
  ByteArrayHeap ByteArrayAcquire ByteArrayNewReserve ByteArrayCopyRelease ByteArrayCopyTable
  ByteArrayConcatFrame ByteArrayConcatLinked ByteArrayConcatPrivate ByteArrayConcatModel
  ByteArrayConcatApi ByteArrayConcatPublish ByteArrayConcatDrop ByteArrayHistoryFresh
  ByteArrayHistoryResult.
From SnakeEyes.Examples.StringMutation Require Import Code Proof.

Local Open Scope Z_scope.

Section Link.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc),
    !ghost_mapG Σ nat (list byte)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.

  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation source := (ac_source d γ κ ptr outside f).
  Local Notation snapshot := (ac_snapshot d γ κ ptr outside f token env c pool t interp cls mt).

  (* The same concrete concatenation contract supplies both calls in
     the generic C proof. No snapshot or release premise is needed. *)
  Theorem wp_array_history_linked client api drop e u r v proxy h x xs rows old errors :
    array_length d x = Z.of_nat (S (length xs)) ->
    fntbl_entry client (impl_client_array_history api drop) -∗
    fntbl_entry api (ac_body e) -∗ ac_services d f token env c pool e u r v -∗
    array_drop_code u drop -∗ source e proxy h x xs rows old -∗
    array_inventory u r -∗ heap errors None -∗
    WP call_pair client h proxy {{ snapshot e u r proxy h x xs rows old errors }}.
  Proof.
    iIntros (Hn) "Hclient Hfn #Hservices Hdrop Hsource Hclass Hheap".
    iMod (ac_log_empty old errors) as (η) "Hlog".
    iPoseProof (wp_array_concat_api d γ κ ptr outside f token env c pool t interp cls mt η
      e proxy h x xs rows api u r v Hn with "Hfn Hservices") as "Hapi".
    iPoseProof "Hservices" as "([%Hrt _] & _ & Htables & _)".
    iPoseProof (read_array_tables with "Htables") as "(_ & _ & _ & _ & _ & _ & Hfree)".
    iPoseProof (wp_ac_release token env c pool t interp cls mt η (source e proxy h x xs rows)
      u r v drop Hrt with "Hdrop Hfree") as "Hdec".
    iPoseProof (wp_array_history (ac_model interp xs) _ _ _ client api drop h proxy
      (ACInput false) (ACInput true) (ACWorld old ∅ ∅ errors)
      with "Hclient Hapi Hdec [] [] [] [] [$Hsource $Hclass $Hheap $Hlog]") as "Hcall";
      [iApply ac_test_private|done|done|done|].
    iApply (wp_wand with "Hcall"). iIntros (ret) "(_ & _ & _ & Hpost)".
    by iApply (ac_snapshot_result with "Hpost").
  Qed.
End Link.
