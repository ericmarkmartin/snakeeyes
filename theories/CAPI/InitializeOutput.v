From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Forward Parameters.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* Write a pointer argument into caller-supplied storage, then forward
   every parameter in its original order. Neither load reads the word
   previously in the output cell. *)
Definition initial_write (api : loc) (params : list parameter) (src dest : nat)
    (ls : list loc) : gmap label stmt :=
  let a := default NULL_loc (ls !! src) in
  let d := default NULL_loc (ls !! dest) in
  (<["#0" := !{PtrOp} (Val d) <-{PtrOp} use{PtrOp} (Val a);
             Return (Call (Val api) (zip_with load_arg params ls))]> $∅)%E.

Lemma wp_initialize_output `{!refinedcG Σ} params fn client api vs
    src dest src_name dest_name h d (Φ : val -> iProp Σ) :
  parameter_frame params fn (initial_write api params src dest) ->
  Forall2 well_typed vs params ->
  params !! src = Some (src_name,PtrOp) -> vs !! src = Some (val_of_loc h) ->
  params !! dest = Some (dest_name,PtrOp) -> vs !! dest = Some (val_of_loc d) ->
  fntbl_entry client fn -∗ d ↦|void*| -∗
  (⌜has_layout_loc d void*⌝ -∗ d ↦ val_of_loc h -∗
    WP Call (Val api) (Val <$> vs) {{ Φ }}) -∗
  WP Call (Val client) (Val <$> vs) {{ Φ }}.
Proof.
  iIntros (Hframe Hvs Hsrc Hh Hdest Hd) "Hfn Hd H".
  iApply (wp_parameters _ _ _ _ _ _ Hframe Hvs with "Hfn").
  iIntros (ls Hlayout) "Hargs".
  unfold initial_write. set call := Call (Val api) (zip_with load_arg params ls).
  iApply wps_goto. { reflexivity. } iNext.
  wps_bind. iApply (wp_pointer_parameter _ _ _ _ _ _ _ Hlayout Hsrc Hh with "Hargs").
  iIntros "Hargs".
  (* Reify the evaluated right-hand side as a value, even though its
     bytes encode a location. The remaining load is the destination. *)
  set v := val_of_loc h. wps_bind. subst v.
  iApply (wp_pointer_parameter _ _ _ _ _ _ _ Hlayout Hdest Hd with "Hargs").
  iIntros "Hargs". iApply (wps_store _ _ _ PtrOp _ _ with "Hd").
  - apply val_of_loc_n_length.
  - iIntros (Hly) "Hd". wps_bind.
    iApply (wp_load_call api params ls vs _ Hlayout Hvs with "Hargs").
    iIntros "Hargs". iApply (wp_wand with "[H Hd]").
    { by iApply ("H" with "[] Hd"). }
    iIntros (v) "Hv". iApply wps_return. iFrame "Hv".
    by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
Qed.
