From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed
  GraphCollection GraphSigned AppendLength.
From SnakeEyes.Iris Require Import GraphListExample AppendLengthExample.
From SnakeEyes.CAPI Require Import Indexed Ternary Reference Status Sequence Exception.
From SnakeEyes.Examples.Indexed Require Import Code Proof.
From SnakeEyes.Examples.Length Require AppendLength.

Local Open Scope nat_scope.

Section Access.
  Context `{!refinedcG Σ}.
  Variable runtime : queue_state nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Local Notation maximum := (max_int ssize_t).
  Local Notation seven := Length.AppendLength.report_seven.
  Local Notation model := (AppendLength.signed config profile maximum seven).
  Local Notation get := (sequence_get_spec model runtime receiver owned).

  Lemma wp_get_at client api p w i answer after :
    effect_at (λ start, sequence_read model 8 start i) w answer after ->
    val_to_Z (i2v i ssize_t) ssize_t = Some i ->
    fntbl_entry client (impl_client_sequence_get api) -∗ get api -∗
    receiver p 8 -∗ runtime w None -∗
    WP call_index client p (i2v i ssize_t) {{ v, receiver p 8 ∗
      new_ref_result runtime owned answer after v }}.
  Proof.
    iIntros (Hstep Hi) "Hfn Hapi Hp Hw".
    iPoseProof (wp_sequence_get_client runtime receiver owned model client api p _ i 8 w
      Hi with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out last Hrun) "H".
    destruct (proj1 (Hstep _ _) Hrun) as [-> ->]. done.
  Qed.

  (* The callback reports seven. Read the newly appended occurrence
     at position one, then delete a second occurrence at position two.
     Deletion cannot consume the previously acquired reference. *)
  Lemma wp_retain_self read api delete del p :
    fntbl_entry read (impl_client_sequence_get api) -∗ get api -∗
    fntbl_entry delete (impl_client_sequence_delete del) -∗
    sequence_delete_spec model runtime receiver del -∗
    receiver p 8 -∗ runtime one None -∗
    WP call_index read p (i2v (-6) ssize_t) {{ v,
      WP call_index delete p (i2v (-5) ssize_t) {{ u, ⌜val_to_Z u i32 = Some 0%Z⌝ ∗
        receiver p 8 ∗ optional_ref owned (Some 8) v ∗ runtime shortened None }} }}.
  Proof.
    iIntros "Hread Hapi Hdelete Hdel Hp Hw".
    iPoseProof (wp_get_at read api p one (-6) (Returned 8) two
      (self_get maximum seven eq_refl) with "Hread Hapi Hp Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Hp & Hkeep & Hw)".
    iPoseProof (wp_sequence_delete_client runtime receiver model delete del p
      (i2v (-5) ssize_t) (-5) 8 two eq_refl with "Hdelete Hdel Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (u) "[$ H]".
    iDestruct "H" as (out after Hrun) "H".
    destruct (proj1 (self_delete maximum seven eq_refl _ _) Hrun) as [-> ->]. by iFrame.
  Qed.

  (* A signed lookup can append successfully yet fail the adjusted
     read. Clearing that error leaves the extra item in this profile. *)
  Lemma wp_assign_after_miss read api clear write set p q :
    fntbl_entry read (impl_client_sequence_get api) -∗ get api -∗
    clear_spec runtime (λ _ w after, after = w) clear -∗
    fntbl_entry write (impl_client_sequence_set set) -∗ sequence_set_spec model runtime receiver set -∗
    receiver p 8 -∗ receiver q 4 -∗ runtime shortened None -∗
    WP call_index read p (i2v (-1) ssize_t) {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      WP Call (Val clear) [] {{ _, WP call_three write p (i2v (-4) ssize_t) q {{ u,
        ⌜val_to_Z u i32 = Some 0%Z⌝ ∗ receiver p 8 ∗ receiver q 4 ∗ runtime assigned None }} }} }}.
  Proof.
    iIntros "Hread Hapi #Hclear Hwrite Hset Hp Hq Hw".
    iPoseProof (wp_get_at read api p shortened (-1) (Raised 6) missed
      (out_of_range maximum seven eq_refl) with "Hread Hapi Hp Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Hp & $ & Hw)".
    iApply (wp_wand with "(Hclear Hw)"). iIntros (_) "H".
    iDestruct "H" as (mid ->) "Hw".
    iPoseProof (wp_sequence_set_client runtime receiver model write set p (i2v (-4) ssize_t)
      (-4) q 8 4 missed eq_refl with "Hwrite Hset Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (u) "($ & $ & H)".
    iDestruct "H" as (out after Hrun) "H".
    destruct (proj1 (self_set maximum seven eq_refl _ _) Hrun) as [-> ->]. done.
  Qed.

  (* At capacity the nonnegative read succeeds. A negative read
     enters the length callback and fails with the allocation error. *)
  Lemma wp_at_capacity read api p :
    fntbl_entry read (impl_client_sequence_get api) -∗ get api -∗
    receiver p 8 -∗ runtime assigned None -∗
    WP call_index read p (i2v 3 ssize_t) {{ v,
      WP call_index read p (i2v (-1) ssize_t) {{ u, ⌜val_to_loc u = Some NULL_loc⌝ ∗
        receiver p 8 ∗ optional_ref owned (Some 4) v ∗ runtime assigned (Some 7) }} }}.
  Proof.
    iIntros "#Hread #Hapi Hp Hw".
    iPoseProof (wp_get_at read api p assigned 3 (Returned 4) assigned
      (direct_read maximum seven) with "Hread Hapi Hp Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Hp & Hkeep & Hw)".
    iPoseProof (wp_get_at read api p assigned (-1) (Raised 7) assigned
      (failed_get maximum seven) with "Hread Hapi Hp Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (u) "($ & $ & $)". done.
  Qed.
End Access.
