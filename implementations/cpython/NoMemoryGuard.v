From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe TypeChecks NoMemoryCode.

Local Open Scope string_scope.

Record oom_env := OomEnv {
  memory_class : loc;
  memory_function : loc;
  memory_message : loc;
  memory_type : loc;
  memory_is_type : loc;
  memory_install : loc;
  memory_fatal : loc;
  memory_get : loc;
}.

Definition no_memory_body e :=
  impl__PyErr_NoMemory (memory_class e) (memory_function e) (memory_message e)
    (memory_is_type e) (memory_install e) (memory_fatal e) (memory_get e).

Lemma memory_guard_helpers f :
  impl_Py_TYPE = ProtocolCode.impl_Py_TYPE ∧
  impl_Py_IS_TYPE f = ProtocolCode.impl_Py_IS_TYPE f.
Proof. done. Qed.

Section Guard.
  Context `{!refinedcG Σ}.

  Definition memory_entries e helper : iProp Σ :=
    (fntbl_entry helper (no_memory_body e) ∗
     fntbl_entry (memory_type e) impl_Py_TYPE ∗
     fntbl_entry (memory_is_type e) (impl_Py_IS_TYPE (memory_type e)))%I.

  (* The exception class is initialized. Its global pointer is
     readable and its metaclass has a live allocation. *)
  Definition initialized_class e p t : iProp Σ :=
    (⌜has_layout_loc (memory_class e) void*⌝ ∗ (∃ q, memory_class e ↦{q} val_of_loc p) ∗
     object_type p t ∗ loc_in_bounds t 0)%I.

  (* Comparing ob_type against NULL uses Caesium's null-pointer
     rule. No permission for an object at NULL is needed. *)
  Lemma wp_is_type_null get_type test p t :
    fntbl_entry get_type impl_Py_TYPE -∗ fntbl_entry test (impl_Py_IS_TYPE get_type) -∗
    object_type p t -∗ loc_in_bounds t 0 -∗
    WP call_pair test p NULL_loc {{ v, ⌜v = i2v 0 i32⌝ ∗ object_type p t }}.
  Proof.
    iIntros "#Htype #Hfn Hobj #Ht".
    iApply (wp_type_pair with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_left_operand.
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iApply ("Hget" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_test_nonnull with "Ht"). iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    by iFrame.
  Qed.

  Definition memory_test e :=
    Call (Val (memory_is_type e)) [UnOp (CastOp PtrOp) PtrOp
      (use{PtrOp} (Val (memory_class e)))%E; Val NULL_loc].

  Lemma wp_memory_test e p t :
    fntbl_entry (memory_type e) impl_Py_TYPE -∗
    fntbl_entry (memory_is_type e) (impl_Py_IS_TYPE (memory_type e)) -∗
    initialized_class e p t -∗
    WP memory_test e {{ v, ⌜v = i2v 0 i32⌝ ∗ initialized_class e p t }}.
  Proof.
    iIntros "#Htype #Hfn (%Halign & Hpointer & Hobj & #Ht)".
    iDestruct "Hpointer" as (q) "Hpointer".
    iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_deref with "Hpointer"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hpointer". rewrite mem_cast_id_loc.
    iApply (wp_cast_loc _ _ p); first apply val_to_of_loc. iNext.
    iApply @wp_value. simpl.
    iPoseProof (wp_is_type_null with "Htype Hfn Hobj Ht") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hobj]".
    iSplit; first done. iFrame "Hobj Ht". iSplit; first done. by iExists q.
  Qed.
End Guard.
