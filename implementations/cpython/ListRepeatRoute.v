From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListRoots Fields SizeDispatch
  ListRepeatSlot ListRepeatModel ListRepeatCode RepeatProbe RepeatDispatch.

Local Open Scope Z_scope.

Section Route.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation runtime_at := (list_runtime_at token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).

  Definition list_repeat_path table fn :=
    (methods SeqMethods (ptr (family_class effects ListPayload)) table ∗
     repeat_method true table (Some fn))%I.

  (* Open just the current row for the dispatch read. Close it before
     calling the slot. Both the list and its declaration can therefore
     be used by the callback, including a reentrant one. *)
  Lemma wp_exact_repeat_path_at roots e api p iv n x header items w table fn Φ :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    list_repeat_path table fn -∗ receiver p x -∗ runtime_at roots w None -∗
    (list_repeat_path table fn -∗ receiver (ptr x) x -∗ runtime_at roots w None -∗
      WP call_index (fn_loc fn) (ptr x) iv {{ repeat_result Φ }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi Hrow Hclass) "Hapi Hget [Htable Hmethod] Hp Hw Hnext".
    iDestruct "Hw" as (pool Hresident) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %[-> _].
    have Hitems := public_contents effects _ _ _ _ _ Hrow.
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (h Hrow')
      "(Hpub & Hentry & Hrest)".
    rewrite Hrow in Hrow'. injection Hrow' as <-.
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hentry)".
    iEval (rewrite Hclass) in "Htype".
    iApply (wp_PySequence_InPlaceRepeat e api (ptr x) iv n _ table true fn Φ Hi
      with "Hapi Hget Htype Htable Hmethod").
    iIntros "Htype Htable Hmethod".
    iApply ("Hnext" with "[$Htable $Hmethod] Hp"). iExists pool.
    iFrame "Hseq Hcounts Hupper Hpool". iSplit; first done.
    iApply (close_list_row _ _ _ _ _ _ _ _ Hrow with "Hpub [Htype Hentry] Hrest").
    iExists base, cap, flags. rewrite Hclass. by iFrame.
  Qed.

  Lemma wp_exact_repeat_path e api p iv n x header items w table fn Φ :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    list_repeat_path table fn -∗ receiver p x -∗ runtime w None -∗
    (list_repeat_path table fn -∗ receiver (ptr x) x -∗ runtime w None -∗
      WP call_index (fn_loc fn) (ptr x) iv {{ repeat_result Φ }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi Hrow Hclass) "Hapi Hget Hpath Hp Hw Hnext".
    iDestruct "Hw" as (roots) "Hw".
    iApply (wp_exact_repeat_path_at roots e api p iv n x header items w table fn Φ
      Hi Hrow Hclass with "Hapi Hget Hpath Hp Hw").
    iIntros "Hpath Hp Hw". iApply ("Hnext" with "Hpath Hp"). by iExists roots.
  Qed.
End Route.
