From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListRoots Fields SizeDispatch
  CountedIdentity TruthDispatch SequenceProbe ListConcatCode ConcatProbe ConcatDispatch.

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

  Lemma list_live_pointer roots w x err :
    live (sequence_heap w) x -> ⊢ valid_pointer (runtime_at roots w err) (ptr x).
  Proof.
    intros Hlive. iIntros "!> Hw".
    iDestruct "Hw" as (pool _) "(_ & Hcounts & _)".
    by iApply (counted_alive _ _ _ _ _ Hlive with "Hcounts").
  Qed.

  Definition list_concat_path table fn :=
    (methods SeqMethods (ptr (family_class effects ListPayload)) table ∗
     concat_method true table (Some fn))%I.

  (* Open just the current row for the dispatch read. Close it before
     calling the slot. Both the list and its declaration can therefore
     be used by the callback, including a reentrant one. *)
  Lemma wp_exact_concat_path_at roots e api p q x header items w table fn Φ :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry api (inplace_concat_body e) -∗ fntbl_entry (cc_type e) impl_Py_TYPE -∗
    loc_in_bounds q 0 -∗ list_concat_path table fn -∗ receiver p x -∗ runtime_at roots w None -∗
    (list_concat_path table fn -∗ receiver (ptr x) x -∗ runtime_at roots w None -∗
      WP call_pair (fn_loc fn) (ptr x) q {{ pointer_result Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros (Hrow Hclass) "Hapi Hget #Hq [Htable Hmethod] Hp Hw Hnext".
    iDestruct "Hw" as (pool Hresident) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %[-> _].
    have Hitems := public_contents effects _ _ _ _ _ Hrow.
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (h Hrow')
      "(Hpub & Hentry & Hrest)".
    rewrite Hrow in Hrow'. injection Hrow' as <-.
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hentry)".
    iEval (rewrite Hclass) in "Htype".
    iApply (wp_PySequence_InPlaceConcat e api (ptr x) q _ table true fn Φ
      with "Hq Hapi Hget Htype Htable Hmethod").
    iIntros "Htype Htable Hmethod".
    iApply ("Hnext" with "[$Htable $Hmethod] Hp"). iExists pool.
    iFrame "Hseq Hcounts Hupper Hpool". iSplit; first done.
    iApply (close_list_row _ _ _ _ _ _ _ _ Hrow with "Hpub [Htype Hentry] Hrest").
    iExists base, cap, flags. rewrite Hclass. by iFrame.
  Qed.

End Route.
