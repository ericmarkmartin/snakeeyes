From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.Iris Require Import Contract Truth.
From SnakeEyes.CAPI Require Import Unary Size Truth.
From SnakeEyes.Examples.Truth Require Import Proof.
From SnakeEyes.CPython Require Import TruthCode TruthOps TruthDispatch.

Section Truth.
  Context `{!refinedcG Σ}.
  Context {W O Slot E : Type}.
  Variable slots : W -> O -> option Slot * option Slot.
  Variable bool_code : Slot -> (bool + addr)%type.
  Variable len_code : Slot -> addr.
  Local Notation result := (api_result bool E).
  Local Notation len_result := (api_result (length_value (max_int ssize_t)) E).
  Variable invoke_bool : Slot -> O -> W -> result -> W -> Prop.
  Variable invoke_len : Slot -> O -> W -> len_result -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* An effective boolean slot may be a singleton fast path. Its action is
     then a pure constant, with no callback or extra state transition. *)
  Definition constant_handler (b : bool) : binding Σ loc result.
  Proof.
    refine {| run := λ p Φ, Φ (Returned b) |}.
    iIntros (p Φ Ψ) "HΦ Hnext". by iApply "Hnext".
  Defined.

  Definition bool_handler s : binding Σ loc result :=
    match bool_code s with
    | inl b => constant_handler b
    | inr fn => truth_binding IsTrue (fn_loc fn)
    end.

  Definition len_handler s : binding Σ loc len_result :=
    size_binding (fn_loc (len_code s)).

  Definition chosen w o :=
    match select_truth (slots w o) with
    | BoolSlot s => match bool_code s with inl b => Immediate b | inr fn => Test fn end
    | LengthSlot s => LengthTest (len_code s)
    | DefaultTrue => Immediate true
    end.

  (* Link the abstract lookup to the current heap. The pointer and slot
     accesses are closed before invoking the selected handler. *)
  Definition truth_heap env : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗ ∃ targets,
      ⌜truth_route_at env p targets = chosen w o⌝ ∗
      valid_constants env p (receiver p o ∗ runtime w None) ∗
      truth_tables p targets (receiver p o ∗ runtime w None) ∗
      receiver p o ∗ runtime w None)%I.

  Lemma wp_truth_forward env test :
    truth_heap env -∗ fntbl_entry test (truth_body env) -∗
    fntbl_entry (type_api env) impl_Py_TYPE -∗
    forwards_truth slots runtime receiver bool_handler len_handler (truth_binding IsTrue test).
  Proof.
    iIntros "#Hheap #Htest #Htype !>" (p o w Φ) "Hp Hw Hnext".
    iDestruct ("Hheap" with "Hp Hw") as (targets Hchosen) "(Hvalid & Htables & Hp & Hw)".
    iApply (wp_truth_dispatch with "Htest Htype Hvalid Htables [$Hp $Hw]").
    iIntros "[Hp Hw]". iPoseProof ("Hnext" with "Hp Hw") as "Hfollow".
    rewrite Hchosen /chosen /truth_handler.
    destruct (select_truth (slots w o)) as [s|s|]; try done.
    rewrite /bool_handler. by destruct (bool_code s).
  Qed.

  Definition truth_handlers : iProp Σ :=
    ((□ ∀ s, selected_spec runtime receiver (truth_choice slots)
        (Some (BoolSlot s)) (invoke_bool s) (bool_handler s)) ∗
     (□ ∀ s, selected_spec runtime receiver (truth_choice slots)
        (Some (LengthSlot s)) (invoke_len s) (len_handler s)))%I.

  Theorem wp_PyObject_IsTrue env test :
    truth_heap env -∗ truth_handlers -∗
    fntbl_entry test (truth_body env) -∗ fntbl_entry (type_api env) impl_Py_TYPE -∗
    generic_truth_spec slots invoke_bool invoke_len runtime receiver (truth_binding IsTrue test).
  Proof.
    iIntros "Hheap [Hbool Hlen] Htest Htype".
    iApply (implement_truth with "[Hheap Htest Htype] Hbool Hlen").
    iApply (wp_truth_forward with "Hheap Htest Htype").
  Qed.

  Definition truth_export op test entry : iProp Σ :=
    match op with
    | IsTrue => ⌜entry = test⌝%I
    | LogicalNot => fntbl_entry entry (impl_PyObject_Not test)
    end.

  Lemma wp_truth_export env op test entry :
    truth_heap env -∗ truth_handlers -∗
    fntbl_entry test (truth_body env) -∗ fntbl_entry (type_api env) impl_Py_TYPE -∗
    truth_export op test entry -∗
    truth_spec slots invoke_bool invoke_len runtime receiver op entry.
  Proof.
    iIntros "Hheap Hhandlers Htest Htype Hentry".
    iPoseProof (wp_PyObject_IsTrue with "Hheap Hhandlers Htest Htype") as "#Hapi".
    rewrite truth_spec_equiv. destruct op; first by iDestruct "Hentry" as %->.
    iDestruct "Hentry" as "#Hentry". iIntros "!>" (p o w) "Hp Hw".
    iApply (wp_PyObject_Not with "Hentry"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Corollary wp_linked_truth env op test entry client :
    truth_heap env -∗ truth_handlers -∗
    fntbl_entry test (truth_body env) -∗ fntbl_entry (type_api env) impl_Py_TYPE -∗
    truth_export op test entry -∗
    fntbl_entry client (match op with
      | IsTrue => Code.impl_client_truth entry
      | LogicalNot => Code.impl_client_not entry
      end) -∗ truth_spec slots invoke_bool invoke_len runtime receiver op client.
  Proof.
    iIntros "Hheap Hhandlers Htest Htype Hentry #Hclient".
    iPoseProof (wp_truth_export with "Hheap Hhandlers Htest Htype Hentry") as "#Hapi".
    iIntros "!>" (p o w) "Hp Hw".
    iApply (wp_truth_client _ _ _ _ _ op with "Hclient Hapi Hp Hw").
  Qed.
End Truth.
