From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward StackArgs TemporaryInt.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* Forward all arguments, save an integer result, then release the
   first pointer. No return-status test precedes the release. *)
Definition release_blocks params ls (temp : loc) it (api release : loc) : gmap label stmt :=
  let owner := default NULL_loc (ls !! 0%nat) in
  (<["#0" := (Val temp) <-{IntOp it} Call (Val api) (zip_with load_arg params ls);
       expr: Call (Val release) [@{expr} use{PtrOp} (Val owner)];
       Return (use{IntOp it} (Val temp))]> $∅)%E.

Definition returns_after params local it fn api release :=
  one_local params local (it_layout it) fn
    (λ ls temp, release_blocks params ls temp it api release).

Lemma wp_return_after `{!refinedcG Σ} name more local it fn api release client
    (p : loc) vs (Φ : val -> iProp Σ) :
  let params := (name,PtrOp) :: more in
  let args := val_of_loc p :: vs in
  returns_after params local it fn api release -> Forall2 well_typed args params ->
  fntbl_entry client fn -∗
  WP Call (Val api) (Val <$> args) {{ saved_result it release Φ p }} -∗
  WP Call (Val client) (Val <$> args) {{ Φ }}.
Proof.
  iIntros (params args Hbody Hvs) "Hfn H".
  iApply (wp_args_local _ _ _ _ _ _ _ _ Hbody Hvs with "Hfn").
  iIntros (ls tmp Hlayout) "Hargs Htmp".
  rewrite /release_blocks. set request := Call (Val api) (zip_with load_arg params ls).
  iApply wps_goto. { reflexivity. } iNext. wps_bind.
  iApply (wp_load_call api params ls args _ Hlayout Hvs with "Hargs").
  iIntros "Hargs". iApply (wp_wand with "H"). iIntros (v) "H".
  inversion Hlayout as [|l ? tail ? Hl Htail]; subst.
  inversion Hvs as [|? ? ? ? _ Hrest]; subst.
  iDestruct "Hargs" as "[Hl Hargs]".
  iDestruct (forget_args more tail vs Htail Hrest with "Hargs") as "Hargs".
  iApply (wps_save_release _ _ _ _ _ _ _ _ _ Hl with "Hl Htmp H").
  iIntros "Hl Htmp Hr". by iFrame.
Qed.
