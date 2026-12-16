From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Array Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool IndexReadApi ListRuntime
  ReferenceCode Retain ListRetain TupleReadLoans.

Local Open Scope Z_scope.

Section Reads.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable q : Qp.
  Variable h : sequence_header Id.
  Variable ys : list Id.
  Variable flags : Z.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation reader := (tuple_reader γ η ptr resident q h ys flags).
  Local Notation arrays := (storage_arrays effects).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation errors := (read_errors arrays runtime TuplePayload).
  Local Notation post :=
    (array_read_post arrays runtime reader owned alive address TupleBorrow).

  (* The two signed checks in PyTuple_GetItem cover the entire index
     type, including negative arguments. The error setter receives the
     interpreter after the temporary header and array loans end. *)
  Theorem wp_tuple_read env api :
    read_entries TupleBorrow env api -∗ errors env -∗
    array_read_spec arrays runtime reader owned alive address TupleBorrow api.
  Proof.
    iIntros "Hfn Herr". iApply (wp_read_loan with "Hfn Herr [] [] []"); try done.
    by iApply tuple_read_loans.
  Qed.

  Lemma wp_tuple_at env api p iv x w i :
    val_to_Z iv ssize_t = Some i ->
    read_entries TupleBorrow env api -∗ (⌜at_index ys i = None⌝ -∗ errors env) -∗
    reader p x -∗ runtime w None -∗
    WP call_index api p iv {{ post p ys x w i }}.
  Proof.
    iIntros (Hi) "Hfn Herr Hp Hw".
    iDestruct (tuple_reader_contents token γ η ptr outside resident reserve effects
      with "Hp Hw") as %Hitems.
    iApply (wp_read_at_loan_guarded arrays runtime reader owned alive address
      TupleBorrow env api p iv ys x w i Hi Hitems with "Hfn Herr [] [] [] Hp Hw"); try done.
    by iApply tuple_read_loans.
  Qed.

  (* The publication supplies the logical payload. Neither the globals
     for IndexError nor the diagnostic helper are needed for a known hit. *)
  Theorem wp_tuple_at_hit env api p iv x w i y :
    val_to_Z iv ssize_t = Some i -> at_index ys i = Some y ->
    read_entries TupleBorrow env api -∗ reader p x -∗ runtime w None -∗
    WP call_index api p iv {{ v, reader p x ∗
      ⌜borrowed alive address w (Some y) v⌝ ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hhit) "Hfn Hp Hw".
    iPoseProof (wp_tuple_at env api p iv x w i Hi with "Hfn [] Hp Hw") as "Hrun".
    { iIntros (Hmiss). congruence. }
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ Hresult]".
    iDestruct "Hresult" as (out after Hread) "Hresult".
    inversion Hread as [z Hz|]; subst; last congruence.
    have -> : z = y by congruence. by iDestruct "Hresult" as "($ & _ & $)".
  Qed.

  Definition tuple_promotion retain :=
    (∃ helper xinc inc, fntbl_entry retain (impl_Py_XNewRef helper) ∗
      fntbl_entry helper (impl__Py_XNewRef xinc) ∗
      fntbl_entry xinc (impl_Py_XINCREF inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  Theorem wp_tuple_promotion retain :
    tuple_promotion retain -∗ xnewref_spec runtime owned alive address retain.
  Proof.
    iDestruct 1 as (helper xinc inc) "(Hapi & Hhelper & Hxinc & Hinc)".
    iApply (wp_Py_XNewRef with "Hapi Hhelper Hxinc Hinc []").
    by iApply list_borrowed_counts.
  Qed.
End Reads.
