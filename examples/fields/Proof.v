From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Errors ExceptionFields LinkCleanup.
Require SnakeEyes.Iris.LinkCleanup SnakeEyes.Iris.SavedIndicator.
From SnakeEyes.CAPI Require Import Unary Binary Stack Reference Exception Binding Forward ExceptionFields.
From SnakeEyes.Examples.Fields Require Import Code.
From SnakeEyes.Examples.Fields Require Export Protect.

Definition getter f :=
  match f with
  | Args => impl_client_args
  | Trace => impl_client_trace
  | Link Cause => impl_client_cause
  | Link ContextLink => impl_client_context
  end.

Definition setter which :=
  match which with Cause => impl_client_set_cause | ContextLink => impl_client_set_context end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : field_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_name client api :
    fntbl_entry client (impl_client_exception_name api) -∗ name_spec model runtime receiver api -∗
    name_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p cls w err Hcls) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_name_nonnull client api p cls w err :
    class_valid (view model) w cls ->
    fntbl_entry client (impl_client_exception_name api) -∗ name_spec model runtime receiver api -∗
    receiver p cls -∗ runtime w err -∗ WP call_ptr client p {{ v, receiver p cls ∗
      ⌜∃ ptr, val_to_loc v = Some ptr /\ ptr.2 <> 0⌝ ∗ runtime w err }}.
  Proof.
    iIntros (Hcls) "#Hfn #Hapi Hp Hw".
    iPoseProof (wp_name with "Hfn Hapi") as "#Hclient".
    iPoseProof ("Hclient" with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hname]".
    iDestruct "Hname" as (ptr bytes q Hname) "[Hbytes Hclose]".
    iSplit; first by iPureIntro; exists ptr; tauto.
    iApply ("Hclose" with "Hbytes").
  Qed.

  Lemma wp_get f client api :
    fntbl_entry client (getter f api) -∗ getter_spec model runtime receiver owned_ref f api -∗
    getter_spec model runtime receiver owned_ref f client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x e w err Hx) "Hp Hw".
    destruct f as [| |[]]; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Lemma wp_set_args client api :
    fntbl_entry client (impl_client_set_args api) -∗ set_args_spec model runtime receiver api -∗
    set_args_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x e value w err Hx) "Hp Hq Hw".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc p; val_of_loc q] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Local Lemma optional_pointer {T} (owned : loc -> T -> iProp Σ) obj v :
    optional_ref owned obj v -∗ ⌜is_Some (val_to_loc v)⌝.
  Proof.
    destruct obj.
    - iDestruct 1 as (ptr [Hv _]) "_". eauto.
    - iIntros "%Hv". eauto.
  Qed.

  (* Both generated setters forward a raw, possibly null pointer. The
     same argument proof serves public and exact counted contracts. *)
  Lemma wp_forward_link which client api (p : loc) (v : val) obj (P : iProp Σ) :
    fntbl_entry client (setter which api) -∗ optional_ref owned_ref obj v -∗
    (optional_ref owned_ref obj v -∗ WP Call (Val api) [Val p; Val v] {{ _,P }}) -∗
    WP Call (Val client) [Val p; Val v] {{ _,P }}.
  Proof.
    iIntros "Hfn Hv Hapi".
    iDestruct (optional_pointer with "Hv") as %[ptr Hptr].
    have Hbody : setter which api = impl_client_set_cause api by destruct which; done.
    rewrite Hbody. iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc p; v] with "Hfn").
    - check_forwarder.
    - constructor; first apply pointer_arg. constructor; last constructor. split.
      + apply val_to_loc_length. eauto.
      + intros st. by rewrite /mem_cast /= Hptr.
    - by iApply "Hapi".
  Qed.

  (* The getter can produce either encoding of NULL. The local slot
     preserves its bytes through the setter call and into Py_DecRef. *)
  Lemma wp_client_clear_context_body client get set drop p (Q : iProp Σ) :
    fntbl_entry client (impl_client_clear_context get set drop) -∗
    WP call_ptr get p {{ v, ⌜is_Some (val_to_loc v)⌝ ∗
      WP call_pair set p NULL_loc {{ _, WP Call (Val drop) [Val v] {{ _,Q }} }} }} -∗
    WP call_ptr client p {{ _,Q }}.
  Proof.
    iIntros "Hfn Hget". iApply (wp_one_local "receiver" "held" with "Hfn"); [done|done|done|].
    iIntros (a r Ha) "Ha Hr". iApply wps_goto.
    { rewrite /local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iApply (wp_wand with "Hget"). iIntros (v) "[%Hv Hset]".
    iApply (wps_saved_value _ _ p _ _ _ _ _ Ha Hv with "Hr").
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha". iApply @wp_value.
    iApply (wp_wand with "Hset"). by iIntros (_) "$".
  Qed.

  Theorem wp_client_clear_context release client get set drop p x e w err :
    instance_of (view model) w x = Some e ->
    fntbl_entry client (impl_client_clear_context get set drop) -∗
    getter_spec model runtime receiver owned_ref (Link ContextLink) get -∗
    set_link_spec model runtime receiver owned_ref ContextLink set -∗
    decref_spec runtime owned_ref release drop -∗ receiver p x -∗ runtime w err -∗
    WP call_ptr client p {{ _, receiver p x ∗
      ∃ t,⌜cleanup model release ContextLink e w err t⌝ ∗ runtime t err }}.
  Proof.
    iIntros (Hx) "Hfn Hget Hset Hdrop Hp Hw".
    iApply (wp_client_clear_context_body with "Hfn").
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    have Hvalid v h : pointer_value v h -> is_Some (val_to_loc v).
    { destruct h as [h|]; first by intros [Hv _]; exists h.
      intros Hv. by exists NULL_loc. }
    have Hnull : pointer_value (val_of_loc NULL_loc) None by apply val_to_of_loc.
    iApply (Iris.LinkCleanup.run_cleanup model runtime receiver owned_ref
      pointer_value release (λ v,is_Some (val_to_loc v)) (val_of_loc NULL_loc) Hvalid Hnull
      ContextLink (getter_entry get) (link_entry set)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _,tt))
      p x e w err Hx with "Hget Hset Hdrop Hp Hw").
  Qed.

  (* The saved occurrence is independent even if it is the context
     being cleared. The final put sees a clear indicator and hence
     has no displaced exception to finalize. *)
  Theorem wp_client_protected_clear (owned : loc -> E -> iProp Σ) replace_exception
      release client take put clear get set drop p x e w err :
    instance_of (view model) w x = Some e ->
    fntbl_entry client (impl_client_protected_clear take put clear) -∗
    fntbl_entry clear (impl_client_clear_context get set drop) -∗
    get_raised_spec runtime owned take -∗
    set_raised_spec runtime owned replace_exception put -∗
    getter_spec model runtime receiver owned_ref (Link ContextLink) get -∗
    set_link_spec model runtime receiver owned_ref ContextLink set -∗
    decref_spec runtime owned_ref release drop -∗ receiver p x -∗ runtime w err -∗
    WP call_ptr client p {{ _, ∃ t, (receiver p x ∗
      ⌜cleanup model release ContextLink e w None t⌝) ∗ runtime t err }}.
  Proof.
    iIntros (Hx) "Hfn Hclear Htake Hput Hget Hset Hdrop Hp Hw".
    iApply (wp_client_protected_clear_body with "Hfn").
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    iEval (rewrite set_raised_spec_equiv) in "Hput".
    iApply (Iris.SavedIndicator.run_cleared runtime replace_exception
      (Iris.Reference.optional_owned pointer_value owned)
      (projected_binding (λ _ : unit, Call (Val take) []) id)
      (projected_binding (λ v, Call (Val put) [Val v]) (λ _,tt))
      (projected_binding (call_ptr clear) (λ _,tt)) (λ v,is_Some (val_to_loc v))
      p w err (λ t, (receiver p x ∗ ⌜cleanup model release ContextLink e w None t⌝)%I)
      with "Htake Hput [] Hw").
    - iIntros (v) "Hv". by iApply (optional_pointer owned err v with "Hv").
    - iIntros "Hw".
      iPoseProof (wp_client_clear_context release clear get set drop p x e w None Hx
        with "Hclear Hget Hset Hdrop Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (_) "[Hp H]".
      iDestruct "H" as (t Ht) "Hw". iExists t. by iFrame.
  Qed.

  Lemma wp_set_link which client api :
    fntbl_entry client (setter which api) -∗ set_link_spec model runtime receiver owned_ref which api -∗
    set_link_spec model runtime receiver owned_ref which client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p v x e value w err Hx) "Hp Hv Hw".
    iApply (wp_forward_link which client api p v value with "Hfn Hv").
    iIntros "Hv". iApply ("Hapi" with "[] Hp Hv Hw"). done.
  Qed.

  Lemma wp_set_trace client api :
    fntbl_entry client (impl_client_set_trace api) -∗ set_trace_spec model runtime receiver api -∗
    set_trace_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x e value w Hx) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_context_to_cause_body client get set p (Q : iProp Σ) :
    fntbl_entry client (impl_client_context_to_cause get set) -∗
    WP call_ptr get p {{ v, WP Call (Val set) [Val p; Val v] {{ _, Q }} }} -∗
    WP call_ptr client p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hcall". iApply (wp_unary with "Hfn").
    iIntros (frame blocks Hframe) "Harg". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right|apply val_to_of_loc|exact Hframe|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg");
      [by right|apply val_to_of_loc|exact Hframe|apply val_of_loc_n_length|].
    iNext. iIntros (st') "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (ignored) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iFrame "Hpost". iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
  Qed.

  Lemma wp_context_to_cause client get set p x e w err :
    instance_of (view model) w x = Some e ->
    fntbl_entry client (impl_client_context_to_cause get set) -∗
    getter_spec model runtime receiver owned_ref (Link ContextLink) get -∗
    set_link_spec model runtime receiver owned_ref Cause set -∗
    receiver p x -∗ runtime w err -∗ WP call_ptr client p {{ _, receiver p x ∗
      ∃ after, ⌜replace model (Link Cause) e (linked model ContextLink w e) w err after⌝ ∗
        runtime after err }}.
  Proof.
    iIntros (Hx) "Hfn Hget Hset Hp Hw".
    iApply (wp_context_to_cause_body with "Hfn").
    by iApply (wp_transfer_calls model runtime receiver owned_ref ContextLink Cause get set
      p x e w err Hx with "Hget Hset Hp Hw").
  Qed.

  (* With no old cause there is no release callback that might overwrite
     the field between the store and return. This includes an empty context. *)
  Corollary wp_first_cause client get set p x e w err :
    instance_of (view model) w x = Some e -> linked model Cause w e = None ->
    fntbl_entry client (impl_client_context_to_cause get set) -∗
    getter_spec model runtime receiver owned_ref (Link ContextLink) get -∗
    set_link_spec model runtime receiver owned_ref Cause set -∗
    receiver p x -∗ runtime w err -∗ WP call_ptr client p {{ _, receiver p x ∗
      ∃ after, ⌜linked model Cause after e = linked model ContextLink w e /\
        suppressed model after e = true⌝ ∗ runtime after err }}.
  Proof.
    iIntros (Hx Hempty) "Hfn Hget Hset Hp Hw".
    iPoseProof (wp_context_to_cause client get set p x e w err Hx
      with "Hfn Hget Hset Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hafter]".
    iDestruct "Hafter" as (after Hreplace) "Hw".
    iExists after. iFrame. iPureIntro. eapply first_cause; eassumption.
  Qed.
End Clients.
