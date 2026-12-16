From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction Result Collections SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReservePool ReferenceCounts ReleaseCounts
  ListRows ListRuntime Increment ListExtendTemporary ListExtendAccess ListCollectModel
  ListCollectEmpty ListCollectResult ListCollectApi.
From SnakeEyes.Examples.Collections Require Import Code.

Local Open Scope Z_scope.

Section Clients.

  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).

  Variable effects : sequence_effects Id loc.

  Local Notation guard := (extension_guard γ outside resident).
  Local Notation extra := (extension_extra ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation code := (collection_entries token γ η ptr outside resident reserve effects).
  Variable base : collection_model (sequence_world Id) Id loc.
  Local Notation model := (list_collection effects base).

  (* Specialize the public collection postcondition to exact lists and
     tuples. The caller also recovers any external tuple storage loan. *)
  Lemma wp_sequence_list_call c api none is_list p w y hy ys :
    collection_layout ptr effects c -> live (sequence_heap w) none ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    sequence_class hy = family_class effects (extension_family is_list) ->
    (∀ err after, on_build_error effects AllocationFailed w err after -> incomplete_lists after) ->
    (∀ z before, on_item_release effects z before before) ->
    (resident y -> (0 < outside y)%nat) ->
    code c api none is_list -∗ receiver p y -∗ extra is_list y hy ys -∗
    low_count (ptr none) (max_int u32) -∗ runtime w None -∗
    WP call_ptr api p {{ v, extra is_list y hy ys ∗ low_count (ptr none) (max_int u32) ∗
      receiver p y ∗ object_post runtime owned (collect_call model SequenceList y w) v }}.
  Proof.
    iIntros (Hlayout Hnone Hy Hclass Hclean Hsame Hprotected)
      "Hcode [-> Hy] Hextra Hnone Hw".
    iPoseProof (guard_argument γ ptr outside resident y Hprotected with "[$Hy]") as "Hguard"; first done.
    iPoseProof (wp_PySequence_List_exact token γ η ptr outside resident reserve effects
      c api none is_list w y hy ys Hlayout Hnone Hy Hclass Hclean Hsame
      with "Hcode Hguard Hextra Hnone Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hguard & $ & $ & Hresult)".
    iPoseProof (guard_handle γ ptr outside resident y with "Hguard") as "$".
    iDestruct "Hresult" as (out after Hstep) "Hresult". iExists out, after. iFrame.
    iPureIntro. by apply (proj2 (list_conversion effects base _ _ _ _ _ _ _ Hy Hclass)).
  Qed.

  Theorem wp_client_sequence_list_exact c client api none is_list p w y hy ys :
    collection_layout ptr effects c -> live (sequence_heap w) none ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    sequence_class hy = family_class effects (extension_family is_list) ->
    (∀ err after, on_build_error effects AllocationFailed w err after -> incomplete_lists after) ->
    (∀ z before, on_item_release effects z before before) ->
    (resident y -> (0 < outside y)%nat) ->
    fntbl_entry client (impl_client_sequence_list api) -∗
    code c api none is_list -∗ receiver p y -∗ extra is_list y hy ys -∗
    low_count (ptr none) (max_int u32) -∗ runtime w None -∗
    WP call_ptr client p {{ v, extra is_list y hy ys ∗ low_count (ptr none) (max_int u32) ∗
      receiver p y ∗ object_post runtime owned (collect_call model SequenceList y w) v }}.
  Proof.
    iIntros (Hlayout Hnone Hy Hclass Hclean Hsame Hprotected) "Hclient Hcode Hp Hextra Hnone Hw".
    iApply (wp_forward_ptr with "Hclient").
    by iApply (wp_sequence_list_call c api none is_list p w y hy ys
      Hlayout Hnone Hy Hclass Hclean Hsame Hprotected with "Hcode Hp Hextra Hnone Hw").
  Qed.

  Theorem wp_client_sequence_list_rows c client api none is_list p w y hy ys :
    collection_layout ptr effects c -> live (sequence_heap w) none ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    sequence_class hy = family_class effects (extension_family is_list) ->
    (∀ err after, on_build_error effects AllocationFailed w err after -> incomplete_lists after) ->
    (∀ z before, on_item_release effects z before before) ->
    (resident y -> (0 < outside y)%nat) ->
    fntbl_entry client (impl_client_sequence_list api) -∗
    code c api none is_list -∗ receiver p y -∗ extra is_list y hy ys -∗
    low_count (ptr none) (max_int u32) -∗ runtime w None -∗
    WP call_ptr client p {{ v, extra is_list y hy ys ∗ low_count (ptr none) (max_int u32) ∗
      receiver p y ∗
      ((∃ x, ⌜new_list_at effects w x ∧ x ≠ y⌝ ∗ optional_ref owned (Some x) v ∗
          runtime (copied effects w ListPayload x ys) None) ∨
       (optional_ref owned None v ∗ ∃ err after,
          ⌜list_materialized effects w ys (Raised err) after⌝ ∗ runtime after (Some err))) }}.
  Proof.
    iIntros (Hlayout Hnone Hy Hclass Hclean Hsame Hprotected) "Hclient Hcode Hp Hextra Hnone Hw".
    iAssert (⌜live (sequence_heap w) y⌝)%I as %Hlive.
    { iDestruct "Hw" as (roots pool _) "[Hseq _]".
      iDestruct (sequence_addresses _ _ _ _ _ _ _ Hy with "Hseq") as %[? _]. done. }
    iPoseProof (wp_client_sequence_list_exact c client api none is_list p w y hy ys
      Hlayout Hnone Hy Hclass Hclean Hsame Hprotected
      with "Hclient Hcode Hp Hextra Hnone Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "($ & $ & $ & Hresult)".
    iDestruct "Hresult" as (out after Hstep) "Hresult".
    apply (proj1 (list_conversion effects base _ _ _ _ _ _ _ Hy Hclass)) in Hstep.
    destruct out as [x|err].
    - destruct Hstep as [Hnew ->]. iLeft. iExists x. iFrame "Hresult".
      iPureIntro. split; first done. intros ->. destruct Hlive as [d Hd].
      destruct Hnew as [Hfresh _]. by rewrite /object_at Hfresh in Hd.
    - iRight. iDestruct "Hresult" as "[$ Hw]". iExists err, after. by iFrame.
  Qed.
End Clients.
