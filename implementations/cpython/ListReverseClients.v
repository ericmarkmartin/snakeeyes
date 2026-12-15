From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Mutation SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
Require SnakeEyes.Iris.Mutation.
From SnakeEyes.CAPI Require Import Unary Binary Status Mutation Binding.
From SnakeEyes.Examples.Mutation Require Import Code Proof.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState
  ReserveHeap ListRuntime ListAppendApi ListReverse ListReverseApi.

Local Open Scope Z_scope.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Variable effects : sequence_effects Id loc.
  Local Notation reserve := (reserve_heap o c d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).

  Theorem wp_PyList_Reverse_binding env slice api sort_effect :
    reverse_entries env slice api -∗ Iris.Mutation.order_spec runtime receiver arrays
      sort_effect ReverseList (int_binding status_code (call_ptr api)).
  Proof. rewrite -order_spec_equiv. apply wp_PyList_Reverse. Qed.

  Theorem wp_linked_list_append_reverse env e slice client append reverse p q x y items w :
    resize_allowed interp effects -> contents arrays ListPayload w x = Some items ->
    fntbl_entry client (impl_client_append_reverse append reverse) -∗
    list_append_code token o c d env e append -∗ reverse_entries env slice reverse -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q y ∗ ∃ out after,
      ⌜match out with
       | Returned _ => contents arrays ListPayload after x = Some (y :: rev items)
       | Raised ex => index_failure arrays ResizeFailed w ex after end⌝ ∗
      int_result runtime status_code out after v }}.
  Proof.
    iIntros (Hfail Hitems) "Hclient Happend Hreverse Hp Hq Hw".
    iApply (wp_append_reverse_client _ _ _ (λ _ _ _ _, False) _ _ _ _ _ _ _ _ _ Hitems
      with "Hclient [Happend] [Hreverse] Hp Hq Hw").
    - by iApply (wp_PyList_Append with "Happend").
    - by iApply (wp_PyList_Reverse with "Hreverse").
  Qed.
End Clients.
