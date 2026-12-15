From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Mutation ProbeOverride SetAdd.
Require SnakeEyes.Runtime.SetOverride SnakeEyes.Runtime.SetLayout SnakeEyes.Runtime.SetGrowth
  SnakeEyes.Runtime.SetRestart SnakeEyes.Runtime.SetCleanup.
From SnakeEyes.CAPI Require Import Unary Binary Reference Status Mutation.
From SnakeEyes.Examples.Mutation Require Import Code Proof.

Section Outcomes.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : loc -> O -> iProp Σ.
  Variable m : table_model W O E.

  Lemma wp_add_known client api p q x key w out after :
    mutable_set m w x -> effect_at (add_key m x key) w out after ->
    fntbl_entry client (impl_client_set_add api) -∗ set_add_spec runtime receive m api -∗
    receive p x -∗ receive q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receive p x ∗ receive q key ∗
      int_result runtime status_code out after v }}.
  Proof.
    iIntros (Hvalid Hknown) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_add_client runtime receive m client api p q x key w Hvalid
      with "Hfn Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r last Hrun) "H". by apply Hknown in Hrun as [-> ->].
  Qed.

  Lemma wp_add_contains_known client put test p q x key w out after :
    mutable_set m w x ->
    (∀ mid, add_key m x key w (Returned tt) mid -> table_family m SetTable mid x) ->
    effect_at (add_contains m x key) w out after ->
    fntbl_entry client (impl_client_set_add_contains put test) -∗
    set_add_spec runtime receive m put -∗ key_spec runtime receive m (ContainsKey SetTable) test -∗
    receive p x -∗ receive q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receive p x ∗ receive q key ∗
      int_result runtime bool_code out after v }}.
  Proof.
    iIntros (Hvalid Hnext Hknown) "Hfn Hput Htest Hp Hq Hw".
    iPoseProof (wp_add_contains runtime receive m client put test p q x key w Hvalid Hnext
      with "Hfn Hput Htest Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r last Hrun) "H". by apply Hknown in Hrun as [-> ->].
  Qed.
End Outcomes.

Section Callbacks.
  Context `{!refinedcG Σ}.
  Variable runtime : world -> option failure -> iProp Σ.
  Variable receive : loc -> nat -> iProp Σ.
  Variable backend : set_backend world nat failure.
  Local Notation m := (SetOverride.model backend).
  Local Notation put := (set_add_spec runtime receive m).
  Local Notation check := (key_spec runtime receive m (ContainsKey SetTable)).

  Lemma wp_callbacks s client api p q :
    fntbl_entry client (impl_client_set_add api) -∗ put api -∗
    receive p 2%nat -∗ receive q 4%nat -∗ runtime (start s) None -∗
    WP call_pair client p q {{ v, receive p 2%nat ∗ receive q 4%nat ∗
      int_result runtime status_code (SetOverride.outcome s) (SetOverride.final s) v }}.
  Proof.
    exact (wp_add_known runtime receive m client api p q 2%nat 4%nat _ _ _
      eq_refl (SetOverride.all_additions backend s)).
  Qed.

  Lemma wp_missing_after_add client api test p q :
    fntbl_entry client (impl_client_set_add_contains api test) -∗ put api -∗ check test -∗
    receive p 2%nat -∗ receive q 4%nat -∗ runtime (start RemoveEntry) None -∗
    WP call_pair client p q {{ v, receive p 2%nat ∗ receive q 4%nat ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime SetOverride.checked None }}.
  Proof.
    exact (wp_add_contains_known runtime receive m client api test p q 2%nat 4%nat _ _ _
      eq_refl (λ _ _, eq_refl) (SetOverride.add_then_miss backend)).
  Qed.

  Lemma wp_failed_add client api test p q :
    fntbl_entry client (impl_client_set_add_contains api test) -∗ put api -∗ check test -∗
    receive p 2%nat -∗ receive q 4%nat -∗ runtime (start EqualityFailure) None -∗
    WP call_pair client p q {{ v, receive p 2%nat ∗ receive q 4%nat ∗
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ runtime SetOverride.add_failure (Some KeyFailure) }}.
  Proof.
    exact (wp_add_contains_known runtime receive m client api test p q 2%nat 4%nat _ _ _
      eq_refl (λ _ _, eq_refl) (SetOverride.no_check_after_failure backend)).
  Qed.
End Callbacks.


Section Layout.
  Context `{!refinedcG Σ}.
  Variable runtime : SetLayout.state -> option SetLayout.failure -> iProp Σ.
  Variable receive owned : loc -> nat -> iProp Σ.
  Local Notation m := SetLayout.model.
  Local Notation x := SetLayout.receiver.
  Local Notation put := (set_add_spec runtime receive m).
  Local Notation take := (set_pop_spec runtime receive owned m).
  Local Notation reset := (set_clear_spec runtime receive m).

  Lemma wp_growth_failure client api p q :
    fntbl_entry client (impl_client_set_add api) -∗ put api -∗
    receive p x -∗ receive q 1004%nat -∗ runtime SetGrowth.four None -∗
    WP call_pair client p q {{ v, receive p x ∗ receive q 1004%nat ∗
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ runtime SetGrowth.failed (Some SetLayout.OutOfMemory) }}.
  Proof.
    exact (wp_add_known runtime receive m client api p q x 1004%nat _ _ _
      eq_refl SetGrowth.resize_error).
  Qed.

  Lemma wp_filled_slot client api p q :
    fntbl_entry client (impl_client_set_add api) -∗ put api -∗
    receive p x -∗ receive q 33%nat -∗ runtime SetRestart.original None -∗
    WP call_pair client p q {{ v, receive p x ∗ receive q 33%nat ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime SetRestart.after_refill None }}.
  Proof.
    exact (wp_add_known runtime receive m client api p q x 33%nat _ _ _
      eq_refl SetRestart.retried_after_refill).
  Qed.

  Lemma wp_reuse client api p q :
    fntbl_entry client (impl_client_set_add api) -∗ put api -∗
    receive p x -∗ receive q 24%nat -∗ runtime SetGrowth.holes None -∗
    WP call_pair client p q {{ v, receive p x ∗ receive q 24%nat ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime SetGrowth.reused None }}.
  Proof.
    exact (wp_add_known runtime receive m client api p q x 24%nat _ _ _
      eq_refl SetGrowth.reused_last).
  Qed.

  Lemma wp_pop client api p w out after :
    effect_at (pop_key m x) w out after ->
    fntbl_entry client (impl_client_set_pop api) -∗ take api -∗
    receive p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receive p x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hknown) "Hfn Hpop Hp Hw".
    iPoseProof (wp_pop_client runtime receive owned m client api p x w eq_refl
      with "Hfn Hpop Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hrun) "H". by apply Hknown in Hrun as [-> ->].
  Qed.

  Lemma wp_pop_after_reuse client api p :
    fntbl_entry client (impl_client_set_pop api) -∗ take api -∗
    receive p x -∗ runtime SetGrowth.reused None -∗
    WP call_ptr client p {{ v, receive p x ∗ optional_ref owned (Some 24%nat) v ∗
      runtime SetCleanup.once None }}.
  Proof. exact (wp_pop client api p _ _ _ SetCleanup.first_pop). Qed.

  Lemma wp_clear_pop client clear pop p w out after :
    effect_at (pop_key m x) (SetCleanup.cleared w) out after ->
    fntbl_entry client (impl_client_set_clear_pop clear pop) -∗ reset clear -∗ take pop -∗
    receive p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receive p x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hknown) "Hfn Hclear Hpop Hp Hw".
    iPoseProof (wp_clear_pop_client runtime receive owned m client clear pop p x w eq_refl
      (λ _ _, eq_refl) with "Hfn Hclear Hpop Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hrun) "H".
    destruct Hrun as (mid & Hclear & Hpop).
    apply SetCleanup.clear_exact in Hclear as ->. by apply Hknown in Hpop as [-> ->].
  Qed.

  Lemma wp_replaced client clear pop p :
    fntbl_entry client (impl_client_set_clear_pop clear pop) -∗ reset clear -∗ take pop -∗
    receive p x -∗ runtime (SetCleanup.original SetLayout.Refill) None -∗
    WP call_ptr client p {{ v, receive p x ∗ optional_ref owned (Some 5%nat) v ∗
      runtime (SetCleanup.at_slot (SetCleanup.cleared (SetCleanup.original SetLayout.Refill)) 5) None }}.
  Proof. exact (wp_clear_pop client clear pop p _ _ _ SetCleanup.pop_replacement). Qed.

  Lemma wp_cleared client clear pop p :
    fntbl_entry client (impl_client_set_clear_pop clear pop) -∗ reset clear -∗ take pop -∗
    receive p x -∗ runtime (SetCleanup.original SetLayout.Ordinary) None -∗
    WP call_ptr client p {{ v, receive p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (SetLayout.emit (SetCleanup.cleared (SetCleanup.original SetLayout.Ordinary))
        SetLayout.Missing) (Some SetLayout.EmptySet) }}.
  Proof. exact (wp_clear_pop client clear pop p _ _ _ SetCleanup.pop_no_replacement). Qed.
End Layout.
