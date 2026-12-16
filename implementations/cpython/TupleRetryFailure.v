From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import OutputBytes SavedRetry.
From SnakeEyes.CPython Require Import SequenceCheck ListRuntime TupleCollectModel
  GCTrackFrame CapsuleTuple GCNewFrame ObjectDropType NoMemoryGuard ReserveState
  ReservePool ReserveHeap ReserveLink CapsuleBuild TupleFreeFrame TupleVacantDrop
  TupleWitness ReserveTake ReserveOutput ReserveIndicator TupleRetry TupleRetryCold
  TupleMiss TupleGC TupleRaw GenericSize.

Local Open Scope Z_scope.

Section Failure.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident (λ _ _, emp%I)).
  Implicit Types (w : sequence_world Id) (x y k : Id) (flags : Z).
  Variable o : tuple_observer.
  Local Notation cls := (family_class effects TuplePayload).

  Variable g : gc_new_env.
  Variable collecting word : Z -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable r : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap env c r t interp error_class mt).
  Local Notation controls := (allocation_controls interp collecting word).
  Local Notation recovery := (recovered env c r t interp error_class mt).

  Variable e : tuple_drop.

  Local Notation cached := (cached_attempt_at token γ η ptr outside resident effects o g
    collecting word env c r t interp error_class mt e).
  Local Notation cold := (cold_attempt_at token γ η ptr outside resident effects o g
    collecting word env c r t interp error_class mt e).
  Local Notation reply := (after_retry r interp error_class).
  Local Notation slot := (saved_slot r interp error_class).
  Local Notation first pool := (selected_error interp pool).
  Local Notation second pool := (selected_error interp (consume_reserve pool)).

  Definition cached_storage x flags z count next :=
    (controls z ∗ type_flags (ptr cls) flags ∗
      witness_cache ptr effects interp x count next)%I.

  (* The first successful tuple allocation also pays for the retry.
     If neither allocation succeeded, the original bucket is empty. *)
  Definition cold_storage w flags z :=
    ((controls z ∗ miss_metadata interp (ptr cls) flags 1) ∨
      ∃ x, ⌜new_tuple_at effects w x ∧ outside x = 0%nat ∧ (ptr x).2 ≠ 0⌝ ∗
        instance_extent (ptr cls) tuple_layout ∗ tuple_ticket token 1 (ptr x) ∗
        cached_storage x flags (after_link z) 1 NULL_loc)%I.

  Definition restored_storage original w cell gcflags b (storage : iProp Σ) :=
    (output_bytes void* original cell ∗ runtime w None ∗ observer_header o g gcflags ∗
      drop_budget t b ∗ destructor_slot (ptr cls) (td_self e) ∗ storage)%I.

  Definition twice_failed original w cell gcflags b storage dst pool :=
    (slot dst (first pool) ∗ recovery (consume_reserve pool) ∗
      restored_storage original w cell gcflags b storage)%I.

  Lemma cached_failure original w x y flags k cell gcflags z b count next pool v :
    val_to_loc v = Some NULL_loc ->
    cached original w x y flags k cell gcflags z b count next pool v -∗
    recovery pool ∗ restored_storage original w cell gcflags b (cached_storage x flags z count next).
  Proof.
    iIntros (Hv) "(Hhdr & Hflags & Hbudget & Hslot & [Hfail|Hok])".
    - iDestruct "Hfail" as "(_ & Hcell & Hw & Hpool & Hctrl & Hcache)".
      rewrite /restored_storage /cached_storage. by iFrame.
    - iDestruct "Hok" as (old (-> & Hnz & _)) "_".
      rewrite val_to_of_loc in Hv. injection Hv as Hnull. by rewrite Hnull in Hnz.
  Qed.

  Lemma cold_failure original w y flags k cell gcflags z b pool v :
    val_to_loc v = Some NULL_loc ->
    cold original w y flags k cell gcflags z b pool v -∗
    recovery pool ∗ restored_storage original w cell gcflags b (cold_storage w flags z).
  Proof.
    iIntros (Hv) "[Hfail|Hallocated]".
    - iDestruct "Hfail" as "(_ & Hcell & Hw & Hpool & Hctrl & Hhdr & Hmeta & Hbudget & Hslot)".
      rewrite /restored_storage. iFrame "Hpool Hcell Hw Hhdr Hbudget Hslot".
      iLeft. by iFrame.
    - iDestruct "Hallocated" as (x Hx) "(Hsize & Hticket & H)".
      iDestruct (cached_failure with "H") as "[$ (Hcell & Hw & Hhdr & Hbudget & Hslot & Hrest)]";
        first exact Hv.
      rewrite /restored_storage. iFrame "Hcell Hw Hhdr Hbudget Hslot".
      iRight. iExists x. by iFrame.
  Qed.

  Lemma cached_retry_failed original w x y flags k cell gcflags z b count next pool dst v :
    val_to_loc v = Some NULL_loc ->
    (∃ written, saved_cell dst written ∗
      reply (cached original w x y flags k cell gcflags z b count next) pool written v) -∗
    twice_failed original w cell gcflags b (cached_storage x flags z count next) dst pool.
  Proof.
    iIntros (Hv) "H". iDestruct (retry_failed with "H") as "[$ H]"; first exact Hv.
    by iApply (cached_failure with "H").
  Qed.

  Lemma cold_retry_failed original w y flags k cell gcflags z b pool dst v :
    val_to_loc v = Some NULL_loc ->
    (∃ written, saved_cell dst written ∗
      reply (cold original w y flags k cell gcflags z b) pool written v) -∗
    twice_failed original w cell gcflags b (cold_storage w flags z) dst pool.
  Proof.
    iIntros (Hv) "H". iDestruct (retry_failed with "H") as "[$ H]"; first exact Hv.
    by iApply (cold_failure with "H").
  Qed.

  (* The generated probe can take, reinstall and inspect the second
     exception while the saved slot still owns the first reference. *)
  Theorem wp_check_retry_failure client original w cell gcflags b storage dst pool :
    inspect_entries c client -∗
    twice_failed original w cell gcflags b storage dst pool -∗
    WP Call (Val client) [] {{ v, ⌜val_to_loc v = Some error_class ∧ error_class.2 ≠ 0⌝ ∗
      twice_failed original w cell gcflags b storage dst pool }}.
  Proof.
    iIntros "Hentries (Hslot & Hpool & Hstorage)".
    iPoseProof (wp_reserve_restore_and_check env c r t interp error_class mt client
      with "Hentries") as "#Hprobe".
    iApply (wp_wand with "(Hprobe Hpool)"). iIntros (v) "[Hv Hpool]".
    iFrame "Hv". rewrite /twice_failed. by iFrame.
  Qed.

  Theorem wp_take_retry_failure api original w cell gcflags b storage dst pool :
    take_entries c api -∗
    twice_failed original w cell gcflags b storage dst pool -∗
    WP Call (Val api) [] {{ u, ⌜u = val_of_loc (second pool) ∧ (second pool).2 ≠ 0⌝ ∗
      slot dst (first pool) ∗ active_error r interp error_class (second pool) ∗
      heap (consume_reserve (consume_reserve pool)) None ∗
      restored_storage original w cell gcflags b storage }}.
  Proof.
    iIntros "Hentries (Hslot & Hpool & Hstorage)".
    iPoseProof (wp_take_recovered with "Hentries Hpool") as "H".
    iApply (wp_wand with "H").
    iIntros (u) "[[$ $] $]". by iFrame.
  Qed.
End Failure.
