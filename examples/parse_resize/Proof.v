From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed StringMutation BufferExports
  BufferAccess ByteArrayExports ExportResize ParseArgs ParseUnits ParseStrings ParseViews.
From SnakeEyes.Iris Require Import Contract Ownership BufferAccess BufferExports ByteArrayExports.
From SnakeEyes.CAPI Require Import Ternary Stack StackThree Branch Reference AsciiConversion
  BufferAccess StringMutation ExportResize ParseArgs ParseViews Status.
From SnakeEyes.Examples.ParseResize Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Client.
  Context {B W E K T O : Type} `{Countable T, Countable O, !refinedcG Σ, !objectsG Σ O,
    !ghost_mapG Σ T (export_view O B), !ghost_mapG Σ O (B * StringMutation.cells)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Variable changes : mutation_model W O E.
  Variable project : W -> byte_state T O B.
  Hypothesis laws : reflects_arrays changes project.
  Variable rest : W -> option E -> iProp Σ.
  Variable m : view_model W O B K T E.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable building : Runtime.StringMutation.storage -> loc -> O -> StringMutation.cells -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.

  Local Notation access := (exports (sources m)).
  Local Notation runtime := (byte_runtime η κ project rest).
  Local Notation handle := (resize_arg owned building MutableBytes).
  Local Notation ticket := (export_ticket γ κ).
  Local Notation parse := (view_api m runtime receiver owned address start auxiliary ticket [Character]).
  Local Notation drop := (release_api access runtime address start auxiliary ticket).
  Local Notation resize := (resize_api changes runtime owned building MutableBytes).
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation tuple := (Indexed.contents (arrays (arguments (sources m))) TuplePayload).
  Local Notation action := (Runtime.ExportResize.probe changes access).

  Theorem wp_resize_pinned client release change api h f target t x obj old fmt w :
    tuple w t = Some [x] -> matches_body [121;42] fmt ->
    Runtime.ExportResize.direct changes access x obj old w ->
    fntbl_entry client (impl_client_resize_pinned release change api) -∗
    parse api -∗ resize change -∗ drop release -∗
    input h t -∗ name f fmt -∗ handle target obj old -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) target {{ z,
      input h t ∗ name f fmt ∗ handle target obj old ∗ ∃ out after,
        ⌜action x obj old 0 w out after ∧
          val_to_Z z i32 = Some (encode_result status_code (-1) out).1⌝ ∗
        runtime after (pending out) }}.
  Proof.
    iIntros (Ht Hfmt Hdirect) "Hfn Hparse Hresize #Hdrop Hh Hfmt Htarget Hw".
    iApply (wp_three_pair (it_layout i32) view_layout "args" "fmt" "target"
      "status" "view" with "Hfn"); [done|done|done|].
    iIntros (a b c q p Ha Hb Hc) "Ha Hb Hc Hq Hp".
    iPoseProof (wp_read m runtime receiver owned address start auxiliary ticket
      api h f p t x fmt w Ht Hfmt with "Hparse Hh Hfmt Hp Hw") as "Hcall".
    iApply wps_goto. { rewrite /three_pair_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_cast_loc _ _ p); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hh & Hfmt & H)".
    iDestruct "H" as (out Hv) "H". iDestruct "H" as (mid Hget) "[Hw Hp]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct out as [i|e]; simpl.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      destruct (Hdirect _ _ Hget) as [Howner Hstorage]. subst obj.
      iDestruct "Hp" as "[Hfields Hticket]".
      iPoseProof (wp_guarded γ η κ changes project laws rest owned building change
        i target (i2v 0 i64) old 0 mid eq_refl ltac:(done) Hstorage
        with "Hresize Hticket Htarget Hw") as "Hresize".
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iApply @wp_value. iApply (wp_wand with "Hresize").
      iIntros (z) "(Hticket & Htarget & H)".
      iDestruct "H" as (res ready (Hguard & Hfit & Hlen & Hz)) "Hw".
      iApply (wps_store _ _ _ (IntOp i32) with "Hq"); first exact (val_to_Z_length _ _ _ Hz).
      iIntros (Hq) "Hq". wps_bind.
      iPoseProof ("Hdrop" $! p i ready (pending res) with "[$Hfields $Hticket] Hw") as "Hdropcall".
      iApply (wp_wand with "Hdropcall"). iIntros (ignored) "[Hp H]".
      iDestruct "H" as (after Hrelease) "Hw".
      iPoseProof (reuse_view with "Hp") as "Hp".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hq Hz with "Hq"). iIntros "Hq".
      iPoseProof (forget_int _ _ _ _ Hq Hz with "Hq") as "Hq".
      iApply wps_return. iFrame "Ha Hb Hc Hq Hp Hh Hfmt Htarget".
      iExists res,after. iFrame. iPureIntro. split; last done.
      exists (Returned i),mid. split; first done. by exists ready.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iApply wps_return. iFrame "Ha Hb Hc Hq Hp Hh Hfmt Htarget".
      iExists (Raised e),mid. iFrame. iPureIntro. split; last done.
      by exists (Raised e),mid.
  Qed.

  (* No hypothesis rules out other outstanding tickets. If there
     are none, this proof still does not forbid release from opening
     a new one or mutating the array. *)
  Corollary wp_direct client release change api h f target t x old fmt w i mid :
    tuple w t = Some [x] -> matches_body [121;42] fmt ->
    (forall r next, acquire access x 0 w r next -> r = Returned i /\ next = mid) ->
    storage_view changes MutableBytes mid (provider i) old ->
    fntbl_entry client (impl_client_resize_pinned release change api) -∗
    parse api -∗ resize change -∗ drop release -∗
    input h t -∗ name f fmt -∗ handle target (provider i) old -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) target {{ z,
      input h t ∗ name f fmt ∗ handle target (provider i) old ∗
      ⌜acquire access x 0 w (Returned i) mid⌝ ∗
      match old with
      | [] => ⌜val_to_Z z i32 = Some 0⌝ ∗
          ∃ after, ⌜Runtime.BufferAccess.release access i None mid after⌝ ∗ runtime after None
      | _::_ => ⌜val_to_Z z i32 = Some (-1)⌝ ∗
          ∃ e failed after, ⌜Runtime.StringMutation.fail changes ActiveExport mid e failed ∧
            storage_view changes MutableBytes failed (provider i) old ∧
            Runtime.BufferAccess.release access i (Some e) failed after⌝ ∗ runtime after (Some e)
      end }}.
  Proof.
    iIntros (Ht Hfmt Hget Hstorage) "Hfn Hparse Hresize Hdrop Hh Hfmt Htarget Hw".
    have Hdirect : Runtime.ExportResize.direct changes access x (provider i) old w.
    { intros j after Hg. by destruct (Hget _ _ Hg) as [[= ->] ->]. }
    iPoseProof (wp_resize_pinned client release change api h f target t x (provider i) old
      fmt w Ht Hfmt Hdirect with "Hfn Hparse Hresize Hdrop Hh Hfmt Htarget Hw") as "H".
    iApply (wp_wand with "H"). iIntros (z) "($ & $ & $ & H)".
    iDestruct "H" as (out after [Hrun Hz]) "Hw". destruct old as [|byte tail].
    - destruct (probe_empty _ _ _ _ _ _ _ Hrun) as [(e & _ & Hbad)|(-> & j & ready & Hacq & Hr)].
      { by destruct (Hget _ _ Hbad). }
      destruct (Hget _ _ Hacq) as [[= ->] ->].
      do 2 (iSplit; first done). iExists after. by iFrame.
    - destruct (probe_nonempty changes access x (provider i) w (byte::tail) out after ltac:(done) Hrun)
        as (e & -> & [Hbad|(j & ready & failed & Hacq & Hfail & Hs & Hr)]).
      { by destruct (Hget _ _ Hbad). }
      destruct (Hget _ _ Hacq) as [[= ->] ->].
      do 2 (iSplit; first done). iExists e,failed,after. by iFrame.
  Qed.
End Client.
