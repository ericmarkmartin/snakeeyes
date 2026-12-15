From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples Counterexamples
  NamedEvaluation SlotProgram SlotBinding SlotExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Size.
From SnakeEyes.CPython Require Import SizeCode SizeDispatch.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedDispatch.

Local Notation limit := (max_int ssize_t).
Local Notation model := (sequence_model limit 5%nat).
Local Notation body := (invoke_body limit 5%nat).
Local Notation converted raw := (convert_scalar limit 5%nat raw).
Local Notation api invoke := (size_spec (lookup_length model) (missing_length model) invoke).

Section Client.
  Context `{!refinedcG Σ}.
  Variable runtime : sequence_state nat -> option nat -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.

  Lemma c_body_contract_equiv size :
    api body runtime receiver size ⊣⊢ api (invoke_length model) runtime receiver size.
  Proof. rewrite !size_spec_equiv. by apply body_contract_equiv. Qed.

  (* The postcondition identifies a real execution of the selected
     named method. The ABI result corresponds to the converted value.
     Conversion can raise even if the named method returned normally. *)
  Theorem wp_length_body client size p x w k :
    effective_slot w x = Some k ->
    fntbl_entry client (impl_client_length size) -∗ api body runtime receiver size -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ∃ raw after n,
      ⌜slot_trace limit 5%nat k x w raw after n ∧
        val_to_Z v ssize_t = Some (abi_length (length_result (converted raw)))⌝ ∗
      receiver p x ∗ runtime after (pending_error (converted raw)) }}.
  Proof.
    iIntros (Hslot) "Hclient Hsize Hp Hw".
    iApply (wp_client_length with "Hclient"). iEval (rewrite size_spec_equiv) in "Hsize".
    iApply (wp_wand with "(Hsize Hp Hw)"). iIntros (v) "H".
    iDestruct "H" as (out Hencoded after Hcall) "(Hp & Hw)".
    destruct (known_slot Hslot Hcall) as (raw & n & Htrace & ->).
    iExists raw, after, n. iFrame. iPureIntro. split; first done.
    by destruct (converted raw).
  Qed.
End Client.

Section Dispatch.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable denotes : loc -> nat -> iProp Σ.
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation state := (selected_state γ η).
  Local Notation shape :=
    (sequence_type γ η receiver_header TuplePayload receiver_items (Some (Override 7))).

  (* The generated C slot and the named method are two implementations
     of one relation. The CPython dispatcher here calls a C slot. No
     trampoline between language machines is assumed. *)
  Theorem wp_paired_body client size env path fn p :
    fntbl_entry client (impl_client_length size) -∗ route_code path env size -∗
    fntbl_entry (fn_loc fn) impl_box_length -∗ route_view path p fn -∗
    shape after_override 3%nat -∗ selected_receiver γ denotes p 3%nat -∗ core after_override None -∗
    WP call_ptr client p {{ v,
      ⌜box_execution limit ∧ val_to_Z v ssize_t = Some 7⌝ ∗ route_view path p fn ∗
      shape after_override 3%nat ∗ selected_receiver γ denotes p 3%nat ∗ core after_override None }}.
  Proof.
    iIntros "Hclient Hroute Hbox Hview Hseq Hp Hw".
    iPoseProof (box_slot γ η denotes path fn with "Hbox") as "Hslot".
    iPoseProof (routed_size_spec _ (missing_length model) (invoke_length model) _ _
      path env size fn (Override 7) (reads_box γ η denotes path fn)
      with "Hroute Hslot") as "Hapi".
    iEval (rewrite -c_body_contract_equiv) in "Hapi".
    iPoseProof (wp_length_body state (box_receiver γ denotes path fn) client size p
      3%nat after_override (Override 7) eq_refl with "Hclient Hapi [Hp Hview] [Hw]") as "H".
    { by iFrame. }
    { rewrite /selected_state. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (raw after n [Htrace Hencoded]) "([Hp Hview] & [_ Hw])".
    have Hrun := slot_computes limit 5%nat after_override 3%nat (Override 7) eq_refl.
    destruct (computes_result _ _ _ _ _ _ _ _ _ Hrun Htrace) as [-> [= ->]].
    iFrame. iPureIntro. split; [apply box_programs|exact Hencoded]. done.
  Qed.
End Dispatch.
