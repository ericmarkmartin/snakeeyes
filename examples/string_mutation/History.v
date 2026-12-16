From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack TwoArgs CheckedPointer.
From SnakeEyes.Examples.StringMutation Require Import Code.

Local Open Scope string_scope.

Section History.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The first result remains live across the second acquisition. Exactly
     one of the two results is dropped if the first call succeeded. *)
  Definition history_steps concat drop p q Φ :=
    (WP call_pair concat p p {{ on_pointer (Φ (val_of_loc NULL_loc)) (λ saved,
      WP call_pair concat p q {{ on_pointer
        (WP call_ptr drop saved {{ _, Φ (val_of_loc NULL_loc) }})
        (λ next, WP call_ptr drop next {{ _, Φ (val_of_loc saved) }}) }}) }})%I.

  Lemma wp_history_steps client concat drop p q Φ :
    fntbl_entry client (impl_client_array_history concat drop) -∗
    history_steps concat drop p q Φ -∗ WP call_pair client p q {{ Φ }}.
  Proof.
    iIntros "Hclient Hstart".
    iApply (wp_pair_frame _ "receiver" "value" with "Hclient"); [done|done|].
    iIntros (a b ls Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct ls as [|s [|t [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hs & Ht & _)".
    indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hstart"). iIntros (v) "H".
    iApply (wps_pointer_branch with "Hs H"). iSplit.
    - iIntros "Hs Hpost". indexed_jump. indexed_jump.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iApply wps_return. by iFrame.
    - iIntros (saved Hs) "Hs Hsecond". indexed_jump. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iApply (wp_wand with "Hsecond"). iIntros (z) "H".
      iApply (wps_pointer_branch with "Ht H"). iSplit.
      + iIntros "Ht Hdrop". indexed_jump. indexed_jump. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Hs with "Hs"). iIntros "Hs".
        iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
        iApply (wp_wand with "Hdrop"). iIntros (u) "Hpost".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        indexed_jump. iApply wps_return. by iFrame.
      + iIntros (next Ht) "Ht Hdrop". indexed_jump. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Ht with "Ht"). iIntros "Ht".
        iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
        iApply (wp_wand with "Hdrop"). iIntros (u) "Hpost".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
        iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
        iApply wps_return. by iFrame.
  Qed.
End History.
