From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Forward Parameters.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* A predicate returning 0 or 1 writes to caller-owned slots. The
   wrapper returns null on failure. On success it reloads the selected
   pointer parameter, reads the output and forwards it to another call. *)
Definition blocks (api next : loc) (params : list parameter) (ls : list loc) (i : nat) : gmap label stmt :=
  let slot := default NULL_loc (ls !! i) in
  (<["#0" := if{IntOp i32, Some "#1"}: Call (Val api) (zip_with load_arg params ls)
              then Goto "#2" else Goto "#3"
   ]> $ <["#1" := Return (Val NULL_loc)
   ]> $ <["#2" := Return (Call (Val next)
        [@{expr} use{PtrOp} (!{PtrOp} (Val slot))])
   ]> $ <["#3" := Goto "#1"]> $∅)%E.

Definition reads_output (params : list parameter) i (fn : function) api next :=
  parameter_frame params fn (λ ls, blocks api next params ls i).

Ltac check_output_call := check_parameters.

Section Output.
  Context `{!refinedcG Σ}.
  Variable slot next : loc.
  Variable Φ : val -> iProp Σ.

  Definition branch v :=
    ((⌜val_to_Z v i32 = Some 0⌝ ∗ Φ (val_of_loc NULL_loc)) ∨
      (⌜val_to_Z v i32 = Some 1⌝ ∗
        WP (use{PtrOp} (Val slot))%E {{ word, WP Call (Val next) [Val word] {{ Φ }} }}))%I.

End Output.

Section Continuation.
  Context `{!refinedcG Σ}.
  Variable slot next : loc.
  Variable Φ : val -> iProp Σ.

  Lemma branch_mono (Ψ : val -> iProp Σ) v :
    branch slot next Φ v -∗ (∀ value, Φ value -∗ Ψ value) -∗ branch slot next Ψ v.
  Proof.
    iIntros "[[%Hrc H]|[%Hrc H]] Hk".
    - iLeft. iSplit; first done. by iApply "Hk".
    - iRight. iSplit; first done. iApply (wp_wand with "H"). iIntros (w) "H".
      by iApply (wp_wand with "H Hk").
  Qed.

  Lemma wp_output_call params i fn api client vs name :
    reads_output params i fn api next -> Forall2 well_typed vs params ->
    params !! i = Some (name,PtrOp) -> vs !! i = Some (val_of_loc slot) ->
    fntbl_entry client fn -∗ WP Call (Val api) (Val <$> vs) {{ branch slot next Φ }} -∗
    WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof.
    iIntros (Hframe Hvs Hname Hslot) "Hfn H".
    iApply (wp_parameters _ _ _ _ _ _ Hframe Hvs with "Hfn").
    iIntros (ls Hlayout) "Hargs".
    unfold blocks. set test := Call (Val api) (zip_with load_arg params ls).
    iApply wps_goto. { reflexivity. }
    iNext. wps_bind. iApply (wp_load_call api params ls vs _ Hlayout Hvs with "Hargs").
    iIntros "Hargs". iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as "[[%Hz H]|[%Hz H]]".
    - iApply wps_if; first exact Hz. simpl.
      iApply wps_goto. { reflexivity. } iNext.
      iApply wps_goto. { reflexivity. } iNext.
      iApply wps_return. iFrame "H". by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
    - iApply wps_if; first exact Hz. simpl.
      iApply wps_goto. { reflexivity. } iNext.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
      iApply (wp_pointer_parameter _ _ _ _ _ _ _ Hlayout Hname Hslot with "Hargs").
      iIntros "Hargs".
      iApply (wp_wand with "H"). iIntros (word) "H".
      iApply (wp_wand with "H"). iIntros (r) "Hr".
      iApply wps_return. iFrame "Hr". by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
  Qed.
End Continuation.
