From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Weakrefs WeakCapture.
From SnakeEyes.Iris Require Import Contract Temporary OptionalObject.
Require SnakeEyes.Iris.Weakrefs.
From SnakeEyes.CAPI Require Import Unary Binary Reference Binding ObjectCall Keyed WithTemporary.

Section Weakrefs.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : weak_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition weak_new_spec k (api : loc) : iProp Σ :=
    (□ ∀ p q obj raw cb w, ⌜callback_input model w raw cb⌝ -∗
      receiver p obj -∗ live_argument receiver q raw -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p obj ∗ live_argument receiver q raw ∗
        object_post runtime owned_ref (make_weak model k obj cb w) v }})%I.

  Definition weak_borrow_spec (api : loc) : iProp Σ :=
    (□ ∀ p ref w, receiver p ref -∗ runtime w None -∗ WP call_ptr api p
      {{ v, receiver p ref ∗ ∃ out after, ⌜read_weak model BorrowTarget ref w out after⌝ ∗
        let '(obj, err) := encode_result (legacy_value model) None out in
        ⌜borrowed live address after obj v⌝ ∗ runtime after err }})%I.

  (* The API guarantees an initialized output only on success and death.
     The binding may leave the slot untouched on an invalid input. *)
  Definition weak_slot slot (out : api_result (option O) E) after : iProp Σ :=
    match out with
    | Returned obj => (∃ ptr, slot ↦ val_of_loc ptr ∗ optional_ref owned_ref obj (val_of_loc ptr) ∗
                                runtime after None)%I
    | Raised e => (slot ↦|void*| ∗ runtime after (Some e))%I
    end.

  Definition weak_get_spec (api : loc) : iProp Σ :=
    (□ ∀ p slot ref w, receiver p ref -∗ slot ↦|void*| -∗ runtime w None -∗
      WP call_pair api p slot {{ v, receiver p ref ∗ ∃ out after,
        ⌜read_weak model AcquireTarget ref w out after⌝ ∗
        ⌜val_to_Z v i32 = Some (optional_status out)⌝ ∗ weak_slot slot out after }})%I.

  Variable cleanup : cleanup_model W O E.
  (* Only a deallocator may use this rule. A live receiver is insufficient. *)
  Variable deallocating cleared : loc -> O -> iProp Σ.

  Definition weak_clear_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj w err, deallocating p obj -∗ runtime w err -∗ WP call_ptr api p
      {{ _, cleared p obj ∗ ∃ after, ⌜clear_weakrefs cleanup obj w after⌝ ∗ runtime after err }})%I.

  Theorem weak_new_spec_equiv k api :
    weak_new_spec k api ⊣⊢ Iris.Weakrefs.weak_new_spec model runtime receiver
      (live_argument receiver) k (object_binding owned_ref (key_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p q obj raw cb w Hcb) "Hp Hq Hw";
      iPoseProof ("Hapi" $! p q obj raw cb w with "[//] Hp Hq Hw") as "Hcall".
    - rewrite -object_resources_equiv. iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & $)".
    - iEval (rewrite -object_resources_equiv) in "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[[$ $] $]".
  Qed.

  Theorem weak_borrow_spec_equiv api :
    weak_borrow_spec api ⊣⊢ Iris.Weakrefs.weak_borrow_spec model runtime receiver
      pointer_value live address (projected_binding (call_ptr api) id).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p ref w _) "Hp Hw".
      iApply (wp_wand with "(Hapi Hp Hw)"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hread) "H". iExists out, after. iSplit; first done.
      destruct out; iDestruct "H" as "[%Hv $]"; iPureIntro; by apply borrowed_equiv.
    - iIntros "#Hapi !>" (p ref w) "Hp Hw".
      iApply (wp_wand with "(Hapi [//] Hp Hw)"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hread Hv) "Hw". iExists out, after. iSplit; first done.
      destruct out; iFrame; iPureIntro; by apply borrowed_equiv.
  Qed.

  (* An invalid receiver need not initialize the out parameter. No
     read or ownership claim can be extracted in the exceptional case. *)
  Definition weak_output slot (out : api_result (option O) E) : iProp Σ :=
    match out with
    | Returned obj => (∃ ptr, slot ↦ val_of_loc ptr ∗ optional_ref owned_ref obj (val_of_loc ptr))%I
    | Raised _ => (slot ↦|void*|)%I
    end.

  Lemma weak_slot_equiv slot out after :
    weak_slot slot out after ⊣⊢ weak_output slot out ∗ runtime after (pending_error out).
  Proof.
    destruct out; last done. iSplit.
    - iIntros "H". iDestruct "H" as (ptr) "(Hslot & Hptr & $)". iExists ptr. by iFrame.
    - iIntros "[H Hw]". iDestruct "H" as (ptr) "[Hslot Hptr]". iExists ptr. by iFrame.
  Qed.

  Definition weak_get_binding (api : loc) : binding Σ loc (api_result (option O) E).
  Proof.
    refine {| run := λ p Φ, (∀ slot, slot ↦|void*| -∗
      WP call_pair api p slot {{ v, ∃ out, ⌜val_to_Z v i32 = Some (optional_status out)⌝ ∗
        weak_output slot out ∗ Φ out }})%I |}.
    iIntros (p Φ Ψ) "H Hk". iIntros (slot) "Hslot".
    iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
    iDestruct "H" as (out Hz) "[Hslot Hout]". iExists out. iFrame "Hslot". iSplit; first done.
    by iApply ("Hk" with "Hout").
  Defined.

  Theorem weak_get_spec_equiv api :
    weak_get_spec api ⊣⊢
    Iris.Weakrefs.weak_get_spec model runtime receiver (weak_get_binding api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p ref w) "Hp Hw". iIntros (slot) "Hslot".
      iApply (wp_wand with "(Hapi Hp Hslot Hw)"). iIntros (v) "[Hp H]".
      iDestruct "H" as (out after Hread Hz) "Hslot". iEval (rewrite weak_slot_equiv) in "Hslot".
      iDestruct "Hslot" as "[Hslot Hw]". iExists out. iFrame "Hslot". iSplit; first done.
      iExists after. by iFrame.
    - iIntros "#Hapi !>" (p slot ref w) "Hp Hslot Hw".
      iPoseProof ("Hapi" with "Hp Hw") as "Hcall". iApply (wp_wand with "(Hcall Hslot)").
      iIntros (v) "H". iDestruct "H" as (out Hz) "[Hslot H]".
      iDestruct "H" as (after Hread) "[$ Hw]". iExists out, after. rewrite weak_slot_equiv.
      by iFrame.
  Qed.

  Theorem weak_clear_spec_equiv api :
    weak_clear_spec api ⊣⊢ Iris.Weakrefs.weak_clear_spec runtime cleanup deallocating cleared
      (projected_binding (call_ptr api) (λ _, tt)).
  Proof. done. Qed.

  Lemma wp_dead_borrow api p ref w info :
    weak_view model w ref = Some info -> target info = None ->
    weak_borrow_spec api -∗ receiver p ref -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p ref ∗
      ⌜borrowed live address w (Some (py_none model)) v⌝ ∗ runtime w None }}.
  Proof.
    intros Hinfo Htarget. rewrite weak_borrow_spec_equiv. iIntros "Hapi Hp Hw".
    iPoseProof (Iris.Weakrefs.run_dead_borrow model runtime receiver pointer_value live address
      (projected_binding (call_ptr api) id) p ref w info Hinfo Htarget with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & %Hlive & %Hv & $)". iPureIntro. by split.
  Qed.

  Lemma wp_known_target api p slot ref w info :
    weak_view model w ref = Some info ->
    weak_get_spec api -∗ receiver p ref -∗ slot ↦|void*| -∗ runtime w None -∗
    WP call_pair api p slot {{ v, ⌜val_to_Z v i32 = Some (optional_status
      (Returned (target info) : api_result (option O) E))⌝ ∗ receiver p ref ∗
      ∃ ptr, slot ↦ val_of_loc ptr ∗ optional_ref owned_ref (target info) (val_of_loc ptr) ∗
       runtime w None }}.
  Proof.
    intros Hinfo. rewrite weak_get_spec_equiv. iIntros "Hapi Hp Hslot Hw".
    iPoseProof (Iris.Weakrefs.run_target model runtime receiver (weak_get_binding api)
      p ref w info Hinfo with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "[Hslot (-> & $ & Hw)]". iSplit; first done.
    iDestruct "Hslot" as (ptr) "[Hslot Hptr]". iExists ptr. by iFrame.
  Qed.

  Variable release : O -> option E -> W -> W -> Prop.

  Definition unobserved_spec k api :=
    unary_spec runtime receiver (unobserved model k) (object_binding owned_ref (call_ptr api)).
  Definition lock_spec api :=
    optional_spec runtime receiver pointer_value owned_ref (read_weak model AcquireTarget)
      (projected_binding (call_ptr api) id).

  Lemma wp_capture_calls client make lock drop k p obj w :
    fntbl_entry client (with_temporary make lock drop) -∗ unobserved_spec k make -∗
    lock_spec lock -∗ decref_spec runtime owned_ref release drop -∗
    object_loan receiver owned_ref wp_if_precond -∗ receiver p obj -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p obj ∗
      object_post runtime owned_ref (capture model release k obj w) v }}.
  Proof.
    rewrite decref_spec_equiv. iIntros "Hfn Hmake Hlock Hdrop Hloan Hp Hw".
    iPoseProof (Iris.Weakrefs.run_capture model runtime receiver pointer_value owned_ref
      wp_if_precond release (projected_binding (call_ptr make) id)
      (projected_binding (call_ptr lock) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt)) k p obj w
      with "Hmake Hlock Hdrop Hloan Hp Hw") as "H".
    iPoseProof (wp_with_temporary client make lock drop p
      (Iris.Weakrefs.capture_post model runtime receiver pointer_value owned_ref release
        k p obj w) with "Hfn H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.
End Weakrefs.
