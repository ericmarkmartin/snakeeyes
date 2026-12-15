From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Length Indexed SequenceStorage BuilderProfile ContainerSize.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples MethodAppend MethodExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck Payload Container.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedDispatch PairedMethod
  PairedMeasure MethodLoan.

Local Notation limit := (max_int ssize_t).
Local Notation world := (sequence_state nat).

Section Graph.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation seq items w :=
    (sequence_type γ η receiver_header ListPayload items (Some (Override 7)) w 3%nat).
  Local Notation state := (append_method_state 5%nat γ η 3%nat receiver_header 7).
  Local Notation held := (root γ 3%nat).

  (* A successful append creates one strong edge from the list to
     itself. The local still owns its original root. *)
  Lemma record_self_edge :
    held -∗ core before_method None -∗ seq receiver_items before_method ==∗
    held ∗ core after_method None ∗ seq [4%nat;4%nat;3%nat] after_method.
  Proof.
    iIntros "Hx Hw [Hseq %Hslot]". iEval (rewrite state_store) in "Hw".
    iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
    set profile := BuilderProfile (λ _, sequence_class receiver_header)
      (λ _, limit) (λ _, 5%nat) (λ _, 5%nat).
    iMod (append_list (builder_effects profile) γ η (storage before_method) rs
      3%nat receiver_header receiver_items 3%nat with "Hs Hseq Hx") as "(Hs & Hseq & Hx & _)".
    iModIntro. iFrame "Hx". iSplitL "Hs Hfault".
    - rewrite state_store. iExists rs. by iFrame.
    - by iFrame.
  Qed.

  (* Carry an arbitrary physical postcondition alongside the logical
     world. The representation of the array and its capacity stay in K. *)
  Definition with_method_graph (K : world -> option nat -> iProp Σ) w err :=
    (held ∗ state w err ∗ K w err)%I.

  Lemma append_once_graph K p path fn append :
    held -∗ core before_method None -∗ seq receiver_items before_method -∗
    append_once K p path fn append -∗ append_once (with_method_graph K) p path fn append.
  Proof.
    iIntros "Hx Hw Hseq Happend Hview".
    iApply wp_fupd. iApply (wp_wand with "(Happend Hview)").
    iIntros (v) "[[%Hv HK]|[%Hv HK]]".
    - iMod (record_self_edge with "Hx Hw Hseq") as "(Hx & Hw & Hseq)".
      iModIntro. iLeft. iSplit; first done. iFrame "Hx Hw HK". iExists _. done.
    - iMod (raise_fault with "Hw") as "Hw".
      iModIntro. iRight. iSplit; first done. iFrame "Hx Hw HK". iExists _. done.
  Qed.

  Lemma return_graph K out after :
    matching_method out after ->
    with_method_graph K after (pending_error out) -∗
    held ∗ core after (pending_error out) ∗ seq (method_items out) after ∗
    K after (pending_error out).
  Proof.
    iIntros (Hmatch) "(Hx & [Hw Hseq] & HK)".
    have Hrow : payloads (storage after) !! 3%nat =
      Some (receiver_header,Published ListPayload (method_items out)).
    { destruct Hmatch as [_ [[-> [-> _]]|[-> [-> _]]]]; done. }
    iDestruct "Hseq" as (items) "[Hseq %Hknown]".
    iAssert ⌜items = method_items out⌝%I as %->.
    { iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
      iDestruct (payload_lookup with "Hs Hseq") as %Hactual.
      iPureIntro. rewrite Hrow in Hactual. by injection Hactual. }
    by iFrame.
  Qed.

  Variable K : world -> option nat -> iProp Σ.
  Variable p : loc.
  Variable path : size_route.
  Variable fn : addr.

  Theorem wp_slot_from_graph client imports size append :
    fntbl_entry client (impl_client_length size) -∗
    route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    route_view path p fn -∗ append_once K p path fn append -∗
    held -∗ core before_method None -∗ seq receiver_items before_method -∗
    WP call_ptr client p {{ v, ∃ out after,
      ⌜matching_method out after ∧ val_to_Z v ssize_t = Some (abi_length out)⌝ ∗
      held ∗ core after (pending_error out) ∗ seq (method_items out) after ∗
      K after (pending_error out) }}.
  Proof.
    iIntros "Hclient Hroute Hfn Hview Happend Hx Hw Hseq".
    iPoseProof (append_once_graph with "Hx Hw Hseq Happend") as "Happend".
    iPoseProof (wp_slot_from_append with "Hclient Hroute Hfn Hview Happend") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after [Hmatch Hv]) "Hpost".
    iExists out, after. iSplit; first done. by iApply (return_graph with "Hpost").
  Qed.

  Variable R : world -> option nat -> iProp Σ.
  Variable t : loc.
  Variable flags : Z.
  Local Notation fields := ((object_type p t ∗ type_flags t flags) ∗ var_size p 3)%I.

  Theorem wp_measure_from_graph client imports size append env direct :
    feature flags (1 ≪ 25) = true ->
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗
    route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    payload_helpers env ListItems -∗ fntbl_entry direct (container_body env ListItems) -∗
    route_view path p fn -∗ append_once K p path fn append -∗
    (K after_method None -∗ fields ∗ (fields -∗ R after_method None)) -∗
    (K before_method (Some 5%nat) -∗ R before_method (Some 5%nat)) -∗
    held -∗ core before_method None -∗ seq receiver_items before_method -∗
    WP call_ptr client p {{ v, ∃ out after,
      ⌜matching_method out after ∧ val_to_Z v ssize_t = Some (abi_length (following_length out))⌝ ∗
      held ∗ core after (pending_error out) ∗ seq (method_items out) after ∗
      R after (pending_error out) }}.
  Proof.
    iIntros (Hflag) "Hclient Hroute Hfn Hhelpers Hdirect Hview Happend Hread Hfail Hx Hw Hseq".
    iPoseProof (append_once_graph with "Hx Hw Hseq Happend") as "Happend".
    iPoseProof (wp_measure_from_append (with_method_graph K) (with_method_graph R)
      p t flags _ _ _ path fn _ _ _ Hflag
      with "Hclient Hroute Hfn Hhelpers Hdirect Hview Happend [Hread] [Hfail]") as "H".
    { iIntros "(Hx & Hw & HK)". iDestruct ("Hread" with "HK") as "[Hfields Hclose]".
      iFrame "Hfields". iIntros "Hfields". iFrame "Hx Hw". by iApply "Hclose". }
    { iIntros "(Hx & Hw & HK)". iFrame "Hx Hw". by iApply "Hfail". }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after [Hmatch Hv]) "Hpost".
    iExists out, after. iSplit; first done. by iApply (return_graph with "Hpost").
  Qed.
End Graph.
