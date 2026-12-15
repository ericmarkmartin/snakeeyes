From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.

Definition index_value v n := val_to_Z v ssize_t = Some n.

Section Slots.
  Context `{!refinedcG Σ}.

  Definition number (p : loc) n : iProp Σ :=
    (∃ v, ⌜has_layout_loc p (it_layout ssize_t) ∧ index_value v n⌝ ∗ p ↦ v)%I.

  Definition output (p : loc) (old : val) (written : option Z) : iProp Σ :=
    match written with
    | None => (⌜has_layout_val old (it_layout ssize_t) ∧ has_layout_loc p (it_layout ssize_t)⌝ ∗
               p ↦ old)%I
    | Some n => number p n
    end.

  Lemma number_layout p n : number p n -∗ p ↦|it_layout ssize_t|.
  Proof.
    iDestruct 1 as (v [Hp Hv]) "Hv". iExists v. iFrame. iPureIntro.
    split; [exact (val_to_Z_length _ _ _ Hv)|done].
  Qed.

  Lemma output_layout p old written : output p old written -∗ p ↦|it_layout ssize_t|.
  Proof.
    destruct written; first by iApply number_layout.
    iIntros "[%H Hp]". iExists old. by iFrame.
  Qed.

  (* An increment is safe while the current index is strictly below a
     representable bound. Reuse this rule for client and runtime loops. *)
  Lemma wps_increment Q Φ a iv i n s :
    has_layout_loc a (it_layout ssize_t) -> val_to_Z iv ssize_t = Some i ->
    i < n -> n ∈ ssize_t ->
    a ↦ iv -∗
    (∀ v, ⌜val_to_Z v ssize_t = Some (i + 1)%Z⌝ -∗ a ↦ v -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val a <-{IntOp ssize_t}
      (use{IntOp ssize_t} (Val a)) +{IntOp ssize_t, IntOp ssize_t} (i2v 1 ssize_t); s)
      {{ Q, Φ }}.
  Proof.
    intros Ha Hi Hlt Hn. iIntros "Hi Hnext". wps_bind.
    wp_bind. iApply (wp_int_local _ _ _ _ _ Ha Hi with "Hi").
    iIntros "Hi".
    iApply (wp_int_arithop _ _ _ _ i 1 (i + 1)); [done|done|done| |].
    { have [? ?] := val_to_Z_in_range _ _ _ Hi. destruct Hn.
      change ((i + 1)%Z ∈ ssize_t). split; lia. }
    iIntros (v Hv). iNext. have Hstep := val_to_of_Z _ _ _ _ Hv.
    iPoseProof (forget_int _ _ _ _ Ha Hi with "Hi") as "Hi".
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hi"); first exact (val_to_Z_length _ _ _ Hstep).
    iIntros (_) "Hi". by iApply ("Hnext" with "[] Hi").
  Qed.
End Slots.
