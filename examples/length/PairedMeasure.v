From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage Length ContainerSize.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples Append
  MethodEffect MethodAppend MethodExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Size ContainerSize Mutation.
From SnakeEyes.CPython Require Import SizeDispatch Probe SequenceCheck ContainerCode Payload
  FeatureSizes Container.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedDispatch PairedMethod.

Local Notation limit := (max_int ssize_t).
Local Notation primitive := (sequence_model limit 5%nat).
Local Notation active :=
  (effectful_methods primitive 5%nat (replace_override 7 TryAppendSelf 7)).
Local Notation world := (sequence_state nat).
Local Notation count items := (Z.of_nat (length items)).

(* A physical size can be read only at a published row with a
   representable length. The result uses the current world. *)
Definition list_measure : container_view world nat limit :=
  λ kind w x,
    match kind, payloads (storage w) !! x with
    | ListItems, Some (_,Published ListPayload items) =>
        match checked_length limit 5%nat (length items) with
        | Returned n => Some n | Raised _ => None end
    | _, _ => None
    end.

Lemma measure_from_payload w x header items n :
  payloads (storage w) !! x = Some (header,Published ListPayload items) ->
  list_measure ListItems w x = Some n -> length_Z n = count items.
Proof.
  intros Hrow. rewrite /list_measure Hrow /checked_length.
  destruct (decide _); last discriminate. by intros [= <-].
Qed.

Lemma readable_after_method :
  readable_after list_measure ListItems (size_action active) 3%nat before_method.
Proof.
  intros n after Hsize. destruct (method_match _ _ Hsize) as [_ Hrow].
  rewrite /list_measure Hrow. by eexists.
Qed.

Definition following_length (out : outcome nat) : outcome nat :=
  match out with Returned _ => Returned 3 | Raised e => Raised e end.

Lemma subsequent_read result after :
  size_then_payload list_measure ListItems (size_action active) 3%nat before_method result after ->
  ∃ out, matching_method out after ∧ length_result result = following_length out ∧
    payloads (storage after) !! 3%nat = Some (receiver_header,Published ListPayload (method_items out)).
Proof.
  destruct result as [n|e].
  - intros [[first Hcall] Hread]. destruct (method_match _ _ Hcall) as [Hmatch Hrow].
    exists (Returned (length_Z first)). split; first done. split; last done.
    have Hn := measure_from_payload _ _ _ _ _ Hrow Hread.
    rewrite /length_result Hn. done.
  - intros Hcall. destruct (method_match _ _ Hcall) as [Hmatch Hrow].
    exists (Raised e). done.
Qed.

Section Physical.
  Context `{!refinedcG Σ}.
  Variable p t : loc.
  Variable flags : Z.
  Hypothesis list_flag : feature flags (1 ≪ 25) = true.

  (* Keep the identity of the selected class and its flags across
     the feature check. The direct read and the dispatcher share
     the same ob_type permission. *)
  Lemma read_specific_list env api n :
    payload_helpers env ListItems -∗ fntbl_entry api (container_body env ListItems) -∗
    reads_size ((object_type p t ∗ type_flags t flags) ∗ var_size p n) (call_ptr api p) n.
  Proof.
    iIntros "(#Htype & #Htest & #Hsize & #Hcache) #Hfn".
    iApply (read_checked_size _ _ "op" _ _ _ _
      (lacks_feature (payload_feature env) (payload_type env) 25)
      (size_call_expr (list_fn env)) with "Hfn [] []"); try done.
    - intros a. exists None, "#1", "#2". split; [done|by left].
    - iIntros "!>" (a Ha). iApply (flag_negate _ _ true).
      iIntros "!>" (Φ) "(Ha & Hobj & Hflags) HΦ".
      iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
      iPoseProof (read_feature_bit _ _ _ t flags 25 with "Htest Hget") as "#Hread"; try done.
      iApply ("Hread" with "[$Ha $Hobj $Hflags]"). iIntros (v Hv) "((Ha & Hobj) & Hflags)".
      rewrite list_flag in Hv. by iApply ("HΦ" with "[] [$Ha $Hobj $Hflags]").
    - iIntros "!>" (a Ha). iApply read_size_call; first done.
      by iApply (read_cached_size false with "Hsize Hcache").
  Qed.

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable denotes : loc -> nat -> iProp Σ.
  Variable sq : loc.
  Variable fn : addr.
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation path := (ThroughSequence t sq).
  Local Notation receiver := (append_handle γ denotes p).

  (* The assumed append operation must update ob_size together with
     the row. It receives ob_type and the slot table during its call. *)
  Definition field_state w err :=
    (core w err ∗ type_flags t flags ∗ ∃ items,
      ⌜payloads (storage w) !! 3%nat = Some (receiver_header,Published ListPayload items)⌝ ∗
      var_size p (count items))%I.

  Lemma field_graph w err : field_state w err -∗ core w err.
  Proof. by iIntros "[$ _]". Qed.

  Local Notation store := (measured_state γ η field_state path fn p).
  Local Notation route := (routed_state field_state path fn p).

  Lemma measured_container env direct :
    payload_helpers env ListItems -∗ fntbl_entry direct (container_body env ListItems) -∗
    container_size_spec list_measure store receiver ListItems direct.
  Proof.
    iIntros "#Hhelpers #Hfn !>" (q x w n Hview) "Hp Hw".
    iAssert ⌜q = p ∧ x = 3%nat⌝%I as %[-> ->].
    { by iDestruct "Hp" as "[[%Hq [[%Hx _] _]] _]". }
    iDestruct "Hw" as "([(Hobj & Hsq & Hslot) (Hg & Hflags & Hsize)] & Hseq)".
    iDestruct "Hsize" as (items Hrow) "Hfield".
    have Hcount := measure_from_payload _ _ _ _ _ Hrow Hview.
    iPoseProof (read_specific_list env direct (count items) with "Hhelpers Hfn") as "#Hread".
    iApply ("Hread" with "[$Hobj $Hflags $Hfield]").
    iIntros (v Hv) "((Hobj & Hflags) & Hfield)".
    iSplit; first by rewrite Hcount. iFrame "Hp Hobj Hsq Hslot Hg Hflags Hseq".
    iExists items. by iFrame.
  Qed.

  Local Notation seq items w :=
    (sequence_type γ η receiver_header ListPayload items (Some (Override 7)) w 3%nat).
  Local Notation handle := (selected_receiver γ denotes).

  (* The extension reports 7 on success. The generated client tests
     that result, then invokes the extracted built-in PyList_Size
     and returns 3. On resize failure the direct read is skipped. *)
  Theorem wp_read_after_method client imports size append env direct :
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗
    route_code path imports size -∗ fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_spec (with_list γ η route 3%nat) (routed_handle γ denotes p) (append_arrays 5%nat) append -∗
    payload_helpers env ListItems -∗ fntbl_entry direct (container_body env ListItems) -∗
    route_view path p fn -∗ type_flags t flags -∗ var_size p 2 -∗
    seq receiver_items before_method -∗ handle p 3%nat -∗ handle p 3%nat -∗
    core before_method None -∗
    WP call_ptr client p {{ v, ∃ out after,
      ⌜matching_method out after ∧ val_to_Z v ssize_t = Some (abi_length (following_length out))⌝ ∗
      route_view path p fn ∗ type_flags t flags ∗ var_size p (count (method_items out)) ∗
      seq (method_items out) after ∗ handle p 3%nat ∗ handle p 3%nat ∗
      core after (pending_error out) }}.
  Proof.
    iIntros "Hclient Hroute Hslot Hapi Hhelpers Hdirect Hview Hflags Hsize Hseq Hp Hq Hw".
    iPoseProof (routed_append_size γ η denotes field_state path fn p field_graph
      imports size append with "Hroute Hslot Hapi") as "Hlength".
    iPoseProof (measured_container env direct with "Hhelpers Hdirect") as "Hlist".
    iPoseProof (wp_list_size_after_len list_measure store receiver
      (lookup_length active) (missing_length active) (invoke_length active)
      client size direct p 3%nat before_method readable_after_method
      with "Hclient Hlength Hlist [Hp Hq] [Hview Hflags Hsize Hw Hseq]") as "H".
    { by iFrame. }
    { iFrame "Hview Hflags Hw". iSplitL "Hsize"; iExists receiver_items; by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (result Hv after Hcall)
      "([[_ Hp] [_ Hq]] & [Hview (Hw & Hflags & Hsize)] & Hseq)".
    destruct (subsequent_read _ _ Hcall) as (out & Hmatch & Hresult & Hrow).
    iDestruct "Hsize" as (xs Hxs) "Hfield". rewrite Hrow in Hxs. injection Hxs as <-.
    iDestruct "Hseq" as (items) "[Hseq %Hslot]".
    iAssert ⌜items = method_items out⌝%I as %->.
    { iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
      iDestruct (payload_lookup with "Hs Hseq") as %Hactual.
      iPureIntro. rewrite Hrow in Hactual. by injection Hactual. }
    have Hpending : pending_error result = pending_error out.
    { destruct result, out; simpl in Hresult |- *; congruence. }
    iExists out, after. rewrite -Hpending. iFrame "Hp Hq Hview Hflags Hfield Hw Hseq".
    iSplit; last done. iPureIntro. split; first done. rewrite -Hresult. by destruct result.
  Qed.
End Physical.
