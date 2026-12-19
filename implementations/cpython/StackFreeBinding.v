From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Contract ReleaseAll.
From SnakeEyes.CAPI Require Import Memory Unary Binary Binding PointerArray.
From SnakeEyes.CPython Require Import VectorOneFrame StackFreeFrame StackFreeLoop StackFreeMemory.

Local Open Scope Z_scope.

Section Binding.
  Context {Id : Type} `{!refinedcG Σ}.
  Variable address : Id -> loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition sf_drop e : binding Σ Id unit :=
    projected_binding (λ x, call_ptr (sf_dec e) (address x)) (λ _, tt).

  (* Implement the same ordered drain as the logical packed-call
     protocol. The last release is performed inside the tail helper,
     after freeing the scratch word and the vector. *)
  Lemma sf_drain e array q bytes xs items key R :
    fntbl_entry (sf_tail e) (sf_last e) -∗ free_api token MemDomain (sf_mem e) -∗
    oa_scratch (array offset{void*}ₗ (-1)) bytes -∗ sf_loan token array q xs -∗
    run (drain_binding (sf_drop e)) (items ++ [key]) (λ _, R) -∗
    sf_drops e (address <$> items) (pointer_array array q xs -∗
      WP call_pair (sf_tail e) array (address key) {{ _, R }}).
  Proof.
    induction items as [|y rest IH]; iIntros "Hfn Hmem Hword Hloan Hrun".
    - iIntros "Hxs". by iApply (wp_sf_tail with "Hfn Hmem Hword Hxs Hloan Hrun").
    - iApply (wp_wand with "Hrun"). iIntros (v) "Hrun".
      by iApply (IH with "Hfn Hmem Hword Hloan Hrun").
  Qed.
End Binding.
