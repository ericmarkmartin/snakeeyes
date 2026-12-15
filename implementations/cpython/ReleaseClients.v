From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Protocol Iteration.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Exception Reference Iteration.
From SnakeEyes.Examples.Iteration Require Import Code Proof.
From SnakeEyes.CPython Require Import ReleaseCode ReferenceCounts ReleaseCounts.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable finalize : Id -> option E -> object_heap Id -> object_heap Id -> Prop.

  Local Notation heap := (object_heap Id).
  Local Notation runtime := (release_runtime γ ptr outside rest).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation release := (released outside finalize).

  Variable capabilities : heap -> Id -> capability -> bool.
  Variable advance : Id -> heap -> api_result (option Id) E -> heap -> Prop.
  Variable is_stop : E -> bool.
  Variable release_stop : E -> heap -> heap -> Prop.
  Variable exception_type : heap -> E -> loc.

  Lemma wp_counted_skip_error client occurred next api xdec dec dealloc check p x h :
    supports CheckIterator (capabilities h x) = true ->
    fntbl_entry client (impl_client_skip_error occurred next api) -∗
    next_spec runtime receiver owned capabilities advance is_stop release_stop next -∗
    occurred_spec runtime exception_type occurred -∗
    fntbl_entry api (impl_Py_DecRef xdec) -∗ fntbl_entry xdec (impl_Py_XDECREF dec) -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside rest finalize dealloc -∗ receiver p x -∗ runtime h None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ∃ item err mid after,
      ⌜next_call advance is_stop release_stop x h item err mid⌝ ∗
      ⌜drop_effect release item err mid after⌝ ∗
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros (Hiter) "Hclient Hnext Hoccurred Ha Hx Hd Htest Hfree Hp Hw".
    iPoseProof (wp_counted_release γ ptr outside rest finalize _ _ _ _ _
      with "Ha Hx Hd Htest Hfree") as "#Hdec".
    by iApply (wp_skip_error with "Hclient Hnext Hdec Hoccurred Hp Hw").
  Qed.
End Clients.
