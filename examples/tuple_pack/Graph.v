From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction SequenceStorage
  BuilderProfile TuplePack Packing.
From SnakeEyes.Iris Require Import ArgumentList Ownership Methods PackState.
From SnakeEyes.CAPI Require Import Unary Binary Stack Reference Binding TuplePack
  HandleTable PackLink.
From SnakeEyes.Examples.TuplePack Require Import Code Proof.

Section Graph.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty : Id.
  Variable tab : table Id.
  Local Notation runtime := (packing_state policy γ η ρ empty).
  Local Notation model := (storage_packing (builder_effects policy) empty).
  Local Notation body := (packs policy γ η ρ empty tab).
  Local Notation hold := (root γ).
  Local Notation receive := (at_pointer tab hold).
  Local Notation ptr := (address tab).

  Lemma wp_empty_cached client api w :
    fntbl_entry client (impl_client_empty api) -∗ body 0%nat api -∗ runtime w None -∗
    WP Call (Val client) [] {{ v,
      ⌜val_to_loc v = Some (ptr empty)⌝ ∗ hold empty ∗ runtime w None }}.
  Proof.
    iIntros "Hfn Hbody Hw". iApply (wp_empty_call with "Hfn").
    iPoseProof (wp_prediction policy γ η ρ empty tab 0%nat api (i2v 0 ssize_t)
      [] [] w eq_refl eq_refl (covers_self _) with "Hbody [] Hw") as "H";
      first by rewrite /borrowed_list big_sepL_nil.
    iApply (wp_wand with "H"). iIntros (v) "($ & _ & $ & $)".
  Qed.

  (* The original portable contract suffices if the implementation's
     choice of allocation identity and capacity is unimportant. *)
  Lemma wp_pair_portable client api x y w :
    fntbl_entry client (impl_client_pair api) -∗ body 2%nat api -∗
    hold x -∗ hold y -∗ runtime w None -∗
    WP call_pair client (ptr x) (ptr y) {{ v,
      hold x ∗ hold y ∗ object_post runtime receive (pack model [x;y] w) v }}.
  Proof.
    iIntros "Hfn Hbody Hx Hy Hw".
    iPoseProof (packing_api policy γ η ρ empty tab _ _ with "Hbody") as "Hapi".
    iPoseProof (wp_pair_pack model runtime receive receive client api (ptr x) (ptr y) x y w
      with "Hfn Hapi [Hx] [Hy] Hw") as "H".
    - by iApply live_pointer.
    - by iApply live_pointer.
    - iApply (wp_wand with "H"). iIntros (v) "[Hx [Hy $]]".
      iSplitL "Hx"; by iApply live_pointer.
  Qed.

  Theorem wp_repeat_predicted client api x w :
    let r := predict policy empty [x;x] w in
    fntbl_entry client (impl_client_repeat api) -∗ body 2%nat api -∗
    hold x -∗ runtime w None -∗
    WP call_ptr client (ptr x) {{ v,
      ⌜val_to_loc v = Some (outcome_pointer tab r.1)⌝ ∗
      hold x ∗ success_refs hold r.1 ∗ runtime r.2 (pending r.1) }}.
  Proof.
    iIntros (r) "Hfn Hbody Hx Hw". iApply (wp_repeat_call with "Hfn").
    iPoseProof (wp_prediction policy γ η ρ empty tab 2%nat api (i2v 2 ssize_t)
      [(ptr x,x);(ptr x,x)] [(ptr x,x)] w eq_refl eq_refl (covers_twice _)
      with "Hbody [Hx] Hw") as "H".
    - rewrite /borrowed_list /= right_id. by iApply live_pointer.
    - iApply (wp_wand with "H"). iIntros (v) "($ & [Hx _] & $ & $)".
      by iApply live_pointer.
  Qed.
End Graph.
