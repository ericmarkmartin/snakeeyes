From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward Stack StackArgs OutputCall WithTemporary.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* Read one output only on success, call its consumer, and release
   the first argument before returning on either path. *)
Definition output_blocks params ls (temp : loc) i (api next release : loc) : gmap label stmt :=
  let owner := default NULL_loc (ls !! 0%nat) in
  let slot := default NULL_loc (ls !! i) in
  (<["#0" := if{IntOp i32, Some "#1"}: Call (Val api) (zip_with load_arg params ls)
              then Goto "#2" else Goto "#3"
   ]> $ <["#1" := expr: Call (Val release) [@{expr} use{PtrOp} (Val owner)];
        Return (Val NULL_loc)
   ]> $ <["#2" := (Val temp) <-{PtrOp}
        Call (Val next) [@{expr} use{PtrOp} (!{PtrOp} (Val slot))];
        expr: Call (Val release) [@{expr} use{PtrOp} (Val owner)];
        Return (use{PtrOp} (Val temp))
   ]> $ <["#3" := Goto "#1"]> $∅)%E.

Definition returns_output params local i fn api next release :=
  one_local params local (void*) fn (λ ls temp, output_blocks params ls temp i api next release).

Lemma wp_output_release `{!refinedcG Σ} name more local i fn api next release client
    (p slot : loc) vs output (Φ : val -> iProp Σ) :
  let params := (name,PtrOp) :: more in
  let args := val_of_loc p :: vs in
  returns_output params local i fn api next release -> Forall2 well_typed args params ->
  params !! i = Some (output,PtrOp) -> args !! i = Some (val_of_loc slot) ->
  fntbl_entry client fn -∗
  WP Call (Val api) (Val <$> args)
    {{ OutputCall.branch slot next (saved_pointer release Φ p) }} -∗
  WP Call (Val client) (Val <$> args) {{ Φ }}.
Proof.
  iIntros (params args Hbody Hvs Hi Hslot) "Hfn H".
  iApply (wp_args_local _ _ _ _ _ _ _ _ Hbody Hvs with "Hfn").
  iIntros (ls tmp Hlayout) "Hargs Htmp".
  destruct (pointer_at _ _ _ _ Hlayout Hi) as (slot_arg & Hpos & Hly).
  rewrite /output_blocks Hpos.
  set request := Call (Val api) (zip_with load_arg params ls).
  iApply wps_goto. { reflexivity. } iNext. wps_bind.
  iApply (wp_load_call api params ls args _ Hlayout Hvs with "Hargs").
  iIntros "Hargs". iApply (wp_wand with "H"). iIntros (v) "H".
  inversion Hlayout as [|owner ? tail ? Hown Htail]; subst.
  inversion Hvs as [|? ? ? ? _ Hrest]; subst.
  iDestruct "H" as "[[%Hz [_ Hdrop]]|[%Hz H]]".
  - iApply wps_if; first exact Hz. simpl.
    iApply wps_goto. { reflexivity. } iNext.
    iApply wps_goto. { reflexivity. } iNext.
    iDestruct "Hargs" as "[Ho Hargs]".
    iDestruct (forget_args more tail vs Htail Hrest with "Hargs") as "Hargs".
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hown with "Ho"). iIntros "Ho".
    iDestruct (forget_pointer _ _ Hown with "Ho") as "Ho".
    iApply (wp_wand with "Hdrop"). iIntros (ignored) "Hr".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return. by iFrame.
  - iApply wps_if; first exact Hz. simpl.
    iApply wps_goto. { reflexivity. } iNext.
    iDestruct (big_sepL2_lookup_acc (λ _ (l : loc) (v : val), l ↦ v)%I
      _ _ _ _ _ Hpos Hslot with "Hargs") as "[Ha Hback]".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_ptr_local _ _ _ Hly with "Ha"). iIntros "Ha".
    iDestruct ("Hback" with "Ha") as "[Ho Hargs]".
    iDestruct (forget_args more tail vs Htail Hrest with "Hargs") as "Hargs".
    iApply (wp_wand with "H"). iIntros (word) "H".
    iApply (wp_wand with "H"). iIntros (r) "Hsaved".
    iApply (wps_save_pointer _ _ _ _ _ _ _ _ Hown with "Ho Htmp Hsaved").
    iIntros "Ho Htmp Hr". by iFrame.
Qed.
