From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Length ObservedLength
  Examples Counterexamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Size.
From SnakeEyes.CPython Require Import SizeCode SizeDispatch.
From SnakeEyes.Examples.Length Require Import Code Proof Paired.

(* Both possible routes through the generated PyObject_Size body.
   The second route must first establish that sq_length is absent. *)
Inductive size_route :=
  | ThroughSequence (t sq : loc)
  | ThroughMapping (t sq mp : loc).

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition route_view path p fn : iProp Σ :=
    match path with
    | ThroughSequence t sq => method_view SeqMethods p t sq (Some fn)
    | ThroughMapping t sq mp =>
        (method_view SeqMethods p t sq None ∗ methods MapMethods t mp ∗
          method MapMethods mp (Some fn))%I
    end.

  Definition route_code path env size : iProp Σ :=
    (fntbl_entry size (size_body ObjectSize env) ∗
     fntbl_entry (py_type env) SizeCode.impl_Py_TYPE ∗
     match path with
     | ThroughSequence _ _ => emp
     | ThroughMapping _ _ _ => fntbl_entry (mapping_size env) (size_body MappingSize env)
     end)%I.

  Local Instance route_code_persistent path env size :
    Persistent (route_code path env size).
  Proof. destruct path; apply _. Qed.

  Local Lemma expose_route k p t table target :
    method_view k p t table target -∗
    method_access k p target (method_view k p t table target).
  Proof. iIntros "H". iExists t, table. iFrame. eauto. Qed.

  Lemma wp_routed_size path env size p fn Φ :
    route_code path env size -∗ route_view path p fn -∗
    (route_view path p fn -∗ WP call_ptr (fn_loc fn) p {{ length_return Φ }}) -∗
    WP call_ptr size p {{ Φ }}.
  Proof.
    iIntros "(Hsize & #Htype & Hmapping) Hview Hk". destruct path as [t sq|t sq mp].
    - iPoseProof (expose_route with "Hview") as "Haccess".
      iApply (wp_size_dispatch with "Htype Hsize Haccess"). done.
    - iDestruct "Hview" as "(Hsq & Hmp & Hslot)".
      iPoseProof (expose_route with "Hsq") as "Haccess".
      iApply (wp_size_dispatch with "Htype Hsize Haccess").
      iIntros "[Hobj Hsq]". iApply object_fallback.
      iPoseProof (expose_route MapMethods p t mp (Some fn) with "[$Hobj $Hmp $Hslot]") as "Haccess".
      iApply (wp_size_dispatch with "Htype Hmapping Haccess").
      iIntros "(Hobj & Hmp & Hslot)". iApply "Hk". by iFrame.
  Qed.

  Context {W O Slot E : Type}.
  Variable lookup : W -> O -> option Slot.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : Slot -> O -> W -> api_result (length_value (max_int ssize_t)) E -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* A reversible loan ties a particular effective slot to the live
     object header, its type and the appropriate method table. Return
     the entire loan before invoking the slot, which may reenter. *)
  Definition reads_slot path fn k :=
    ∀ p x w, receiver p x -∗ runtime w None -∗
      ⌜lookup w x = Some k⌝ ∗ route_view path p fn ∗
      (route_view path p fn -∗ receiver p x ∗ runtime w None).

  Theorem routed_size_spec path env size fn k :
    reads_slot path fn k ->
    route_code path env size -∗
    selected_spec runtime receiver lookup (Some k) (invoke k) (size_binding (fn_loc fn)) -∗
    size_spec lookup missing invoke runtime receiver size.
  Proof.
    intros Hread. rewrite size_spec_equiv.
    iIntros "#Hroute #Hslot !>" (p x w) "Hp Hw".
    iDestruct (Hread p x w with "Hp Hw") as "(%Hlookup & Hview & Hclose)".
    iApply (wp_routed_size with "Hroute Hview"). iIntros "Hview".
    iDestruct ("Hclose" with "Hview") as "[Hp Hw]".
    iApply (wp_wand with "(Hslot [//] Hp Hw)"). iIntros (v) "H".
    iDestruct "H" as (out Hv after Hcall) "(Hp & Hw)".
    iSplit. { iPureIntro. eexists. exact Hv. }
    iExists out. iSplit; first done. iExists after. iFrame.
    iPureIntro. eapply Dispatch; eassumption.
  Qed.
End Dispatch.


Section Box.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable denotes : loc -> nat -> iProp Σ.
  Local Notation limit := (max_int ssize_t).
  Local Notation model := (sequence_model limit 5%nat).
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation state := (selected_state γ η).
  Local Notation shape :=
    (sequence_type γ η receiver_header TuplePayload receiver_items (Some (Override 7))).

  Definition box_receiver path fn p x :=
    (selected_receiver γ denotes p x ∗ route_view path p fn)%I.

  Lemma reads_box path fn :
    reads_slot (lookup_length model) state (box_receiver path fn) path fn (Override 7).
  Proof.
    iIntros (p x w) "[[%Hptr Hp] Hview] [%Hslot Hw]".
    iSplit. { iPureIntro. destruct Hptr as [-> _]. done. }
    iFrame "Hview". iIntros "Hview". by iFrame.
  Qed.

  Lemma box_slot path fn :
    fntbl_entry (fn_loc fn) impl_box_length -∗
    selected_spec state (box_receiver path fn) (lookup_length model) (Some (Override 7))
      (invoke_length model (Override 7)) (size_binding (fn_loc fn)).
  Proof.
    iIntros "#Hbox !>" (p x w _) "Hp Hw". iApply (wp_box_length with "Hbox").
    iExists (checked_length limit 5%nat 7). iSplit; first done.
    iExists w. by iFrame.
  Qed.

  (* The caller supplies a concrete table and the connection between
     the physical pointer and the logical receiver. The extracted
     CPython body checks the sequence table first. If necessary it
     runs the extracted mapping dispatcher before calling box_length. *)
  Theorem wp_pair_cpython_box client size env path fn p :
    fntbl_entry client (impl_client_length size) -∗ route_code path env size -∗
    fntbl_entry (fn_loc fn) impl_box_length -∗ route_view path p fn -∗
    shape after_override 3%nat -∗ selected_receiver γ denotes p 3%nat -∗ core after_override None -∗
    WP call_ptr client p {{ v,
      ⌜size_trace limit TuplePayload (Install (Override 7)) (Returned 7) (after_override,None) ∧
        val_to_Z v ssize_t = Some 7⌝ ∗ route_view path p fn ∗
      shape after_override 3%nat ∗ selected_receiver γ denotes p 3%nat ∗ core after_override None }}.
  Proof.
    have Htrace : size_trace limit TuplePayload (Install (Override 7)) (Returned 7)
      (after_override,None).
    { exact (observed_callback_trace limit TuplePayload (Install (Override 7)) after_override
        (conj eq_refl eq_refl)). }
    iIntros "Hclient Hroute Hbox Hview Hseq Hp Hw".
    iPoseProof (box_slot path fn with "Hbox") as "Hslot".
    iPoseProof (routed_size_spec _ (missing_length model) (invoke_length model) _ _
      path env size fn (Override 7) (reads_box path fn) with "Hroute Hslot") as "Hapi".
    iPoseProof (wp_length_paired γ η state (box_receiver path fn) (selected_graph γ η)
      client size p _ _ _ _ _ _ (InstalledCase _ _) Htrace
      with "Hclient Hapi Hseq [Hp Hview] [Hw]") as "H".
    { by iFrame. }
    { rewrite /selected_state. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hseq & [Hp Hview] & [_ Hw])". by iFrame.
  Qed.
End Box.
