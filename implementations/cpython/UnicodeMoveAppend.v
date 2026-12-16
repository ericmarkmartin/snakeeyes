From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import SequenceCheck SizeDispatch ReserveCells ObjectDrop ObjectRelease
  GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap InitReserve UnicodeClass UnicodeEmpty
  UnicodeNewFrame UnicodeModifiable UnicodeJoinFrame UnicodeJoinMaximum UnicodeJoinSource
  UnicodeJoinText UnicodeAppendPair UnicodeAppendProbe UnicodeCopyViews UnicodeCopyUnits
  UnicodeResizeGuard UnicodeMoveFrame UnicodeMoveWorker UnicodeMoveClient UnicodeMoveRelease
  UnicodeMoveGate UnicodeMoveRegular UnicodeMoveExtend.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope Z_scope.

Section Append.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc d t interp cls mt).

  Definition um_append_entries api env e helper links m c y copy methods N tbl :=
    (ua_pair_code api env (um_runtime e) ∗
      fntbl_entry (uj_length (ua_common env)) ContainerCode.impl_PyUnicode_GET_LENGTH ∗
      ua_probe_code env m ∗ um_worker_entries e m ∗ um_bindings token e helper links c N tbl ∗
      cc_entries (uj_copy (ua_common env)) copy methods y c ∗
      recovery_entries oom gc d (um_error e))%I.

  Definition um_appended pv rt new r flags c a q y b w :=
    (object_type q (nu_type new) ∗ object_type (empty_unicode rt) (nu_type new) ∗
      um_extended token oom gc d t interp cls mt pv new r flags c a q y b w)%I.

  (* Neither operand takes the empty-singleton shortcut. The left
     length is read from the private object itself. A successful
     reallocation only reuses the slot, never the saved pointer. *)
  Theorem wp_um_append api env e helper links m r pv p new c a q y b copy methods flags N tbl w :
    ua_resize env = ur_worker (um_resize e) -> nu_type new = mo_base m ->
    ua_type env = nu_type new -> um_runtime e = reserve_runtime d ->
    feature flags (1 ≪ 28) = true ->
    p.2 ≠ (empty_unicode (um_runtime e)).2 -> q.2 ≠ (empty_unicode (um_runtime e)).2 ->
    (0 < ui_count y)%nat -> uj_text y b -> uj_aligned q y ->
    join_class c (ui_class y) = c -> Z.of_nat (length a + ui_count y) ≤ allocation_limit c ->
    um_append_entries api env e helper links m c y copy methods N tbl -∗
    um_release token (ua_dec env) (um_runtime e) r p (nu_type new) c a -∗
    loc_in_bounds (um_runtime e) (ly_size UnicodeFromCode.struct_runtime) -∗
    pointer_word pv p -∗ uj_plain token new p c a -∗ uj_source q y -∗
    object_type q (nu_type new) -∗ object_type (empty_unicode (um_runtime e)) (nu_type new) -∗
    type_flags (nu_type new) flags -∗ object_slots (nu_type new) (re_slot r) (re_free r) -∗ heap w None -∗
    WP call_pair api pv q {{ _, um_appended pv (um_runtime e) new r flags c a q y b w }}.
  Proof.
    iIntros (Hresize Hty Hbase Hrt Hflags Hp Hq Hpositive Hy Halign Hclass Hfit)
      "(Hapi & Hlen & Hprobe & Hworker & Hbind & Hcopy & Hrecover) Hrelease Hrt
       Hslot (%Htext & [Ht Hticket] & Hrecord & Hdata) Hsource Htag Hempty Hflags Hslots Hheap".
    iApply (wp_um_typed _ _ _ _ _ _ _ _ _ Hflags Hp Hq with
      "Hapi Hrt Hslot [$Ht $Hflags $Htag $Hempty]").
    iIntros "Hslot [[Ht Hflags] [Htag Hempty]]".
    have Hsize : Z.of_nat (length a + ui_count y) ≤ max_int i64.
    { have : allocation_limit c ≤ max_int i64 by destruct c. lia. }
    iApply (um_regular token _ _ _ p _ _ a _ _ _ _ Hty Hbase Hclass Hsize with
      "Hlen Hprobe [$Ht $Hticket $Hrecord $Hdata $Hflags $Htag $Hsource]"); first done.
    iIntros "[[Hobject Hflags] [Htag Hsource]]".
    iPoseProof (um_bind with "Hbind") as "Hsvc".
    iApply (um_extend token oom gc d t interp cls mt env e helper links m r pv p new c a q y b
      copy methods flags w _ Hresize Hty Hrt Hpositive Hy Halign Hclass Hfit with
      "Hworker Hsvc Hcopy Hrelease Hslot Hobject Hsource Hflags Hslots Hrecover Hheap").
    iIntros "Hout". by iFrame.
  Qed.
End Append.
