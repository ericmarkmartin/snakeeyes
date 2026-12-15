From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Mutation
  DictUpdate ProbeOverride UpdateOverride.
From SnakeEyes.CAPI Require Import Binary Ternary Status Mutation.
From SnakeEyes.Examples.Mutation Require Import Code Proof.

Section Dictionary.
  Context `{!refinedcG Σ}.
  Variable runtime : world -> option failure -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.

  (* These statements specialize the same C forwarders as the generic
     mutation examples. Neither a status of zero nor a raised exception
     implies a particular snapshot of the incoming dictionary. *)
  Lemma wp_write m s result after client api p k q :
    write_allowed m DictWrite (start s) 2%nat 4%nat ->
    effect_at (write_call m DictWrite 2%nat 4%nat (Some 9%nat)) (start s) result after ->
    fntbl_entry client (impl_client_dict_set api) -∗
    set_spec runtime receiver m DictWrite api -∗
    receiver p 2%nat -∗ receiver k 4%nat -∗ receiver q 9%nat -∗ runtime (start s) None -∗
    WP call_three client p (val_of_loc k) q {{ v, receiver p 2%nat ∗ receiver k 4%nat ∗
      receiver q 9%nat ∗ int_result runtime status_code result after v }}.
  Proof.
    iIntros (Hvalid Htrace) "Hfn Hapi Hp Hk Hq Hw".
    iPoseProof (wp_set_client runtime receiver m DictWrite client api
      p k q 2%nat 4%nat 9%nat (start s) Hvalid with "Hfn Hapi Hp Hk Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (out final Hstep) "Hv". by apply Htrace in Hstep as [-> ->].
  Qed.

  Lemma wp_set oom s client api p k q :
    fntbl_entry client (impl_client_dict_set api) -∗
    set_spec runtime receiver (writes oom) DictWrite api -∗
    receiver p 2%nat -∗ receiver k 4%nat -∗ receiver q 9%nat -∗ runtime (start s) None -∗
    WP call_three client p (val_of_loc k) q {{ v, receiver p 2%nat ∗ receiver k 4%nat ∗
      receiver q 9%nat ∗ int_result runtime status_code (set_status oom s) (after_set oom s) v }}.
  Proof.
    exact (wp_write (writes oom) s _ _ client api p k q eq_refl (set_at oom s)).
  Qed.

  Lemma wp_empty_failure client api p k q :
    fntbl_entry client (impl_client_dict_set api) -∗
    set_spec runtime receiver (dictionary_writes initially_empty base) DictWrite api -∗
    receiver p 2%nat -∗ receiver k 4%nat -∗ receiver q 9%nat -∗ runtime (start RemoveEntry) None -∗
    WP call_three client p (val_of_loc k) q {{ v, receiver p 2%nat ∗ receiver k 4%nat ∗
      receiver q 9%nat ∗ int_result runtime status_code (Raised AllocationFailure) empty_failure v }}.
  Proof.
    exact (wp_write (dictionary_writes initially_empty base) RemoveEntry
      _ _ client api p k q eq_refl empty_allocation).
  Qed.

  Lemma wp_delete oom s client api p k :
    fntbl_entry client (impl_client_dict_delete api) -∗
    delete_spec runtime receiver (writes oom) DictWrite api -∗
    receiver p 2%nat -∗ receiver k 4%nat -∗ runtime (start s) None -∗
    WP call_pair client p k {{ v, receiver p 2%nat ∗ receiver k 4%nat ∗
      int_result runtime status_code (delete_status s) (after_delete s) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hk Hw".
    iPoseProof (wp_delete_client runtime receiver (writes oom) DictWrite client api
      p k 2%nat 4%nat (start s) eq_refl with "Hfn Hapi Hp Hk Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "Hv". by apply (delete_at oom s) in Hstep as [-> ->].
  Qed.
End Dictionary.
