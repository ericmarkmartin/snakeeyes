From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed Stack Output Branch IntBranch.
From SnakeEyes.CPython Require Import Fields SizeDispatch IndexedFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* The two sequence dispatchers differ in the second operand.
   The slot lookup, function call and pointer return use the same steps. *)
Definition sequence_select (m : loc) sl name :=
  (use{PtrOp} ((!{PtrOp} (Val m)) at{sl} name))%E.

Section Probe.
  Context `{!refinedcG Σ}.

  Definition pointer_result (Φ : val -> iProp Σ) v :=
    (⌜is_Some (val_to_loc v)⌝ ∗ Φ v)%I.

  Lemma wps_sequence_test m table sl name target join yes no Q Φ :
    is_Some (index_of sl.(sl_members) name) ->
    has_layout_loc m void* -> m ↦ val_of_loc table -∗ nullable_method table sl name target -∗
    (m ↦ val_of_loc table -∗ nullable_method table sl name target -∗
      WPs (if target is Some _ then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: (use{PtrOp} (Val m)) &&{PtrOp, PtrOp, i32}
      (sequence_select m sl name) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hname Hm) "Hm Hmethod Hnext".
    iPoseProof (read_local m table Hm) as "#Hread".
    wps_bind. iApply (wp_method_check _ _ _ sl name target
      with "Hread Hm Hmethod"). { exact Hname. }
    iIntros "Hm Hmethod". destruct target.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Hm Hmethod").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Hm Hmethod").
  Qed.

  (* Restore the slot field before calling the method. A callback can
     modify the receiver while this frame retains only stack locals. *)
  Lemma wps_sequence_invoke a b m result p arg second ly table sl name fn Q Ψ Φ :
    is_Some (index_of sl.(sl_members) name) ->
    has_layout_loc a void* -> has_layout_loc m void* ->
    a ↦ val_of_loc p -∗ WP second {{ v, ⌜v = arg⌝ ∗ b ↦|ly| }} -∗
    m ↦ val_of_loc table -∗ result ↦|void*| -∗
    nullable_method table sl name (Some fn) -∗
    (nullable_method table sl name (Some fn) -∗
      WP Call (Val (fn_loc fn)) [Val p; Val arg] {{ pointer_result Φ }}) -∗
    (∀ v, a ↦|void*| -∗ b ↦|ly| -∗ m ↦|void*| -∗ result ↦|void*| -∗
      Φ v -∗ Ψ v) -∗
    WPs (Val result <-{PtrOp} Call (sequence_select m sl name)
      [(use{PtrOp} (Val a))%E; second];
      Return (use{PtrOp} (Val result))) {{ Q, Ψ }}.
  Proof.
    iIntros (Hname Ha Hm) "Ha Hsecond Hm Hr Hmethod Hcall Hnext".
    iDestruct "Hmethod" as "[%Hnil|Hfield]"; first naive_solver.
    iPoseProof (read_local m table Hm) as "#Hread".
    iPoseProof (read_field _ _ _ sl name (fn_loc fn)
      with "Hread") as "#Hslot". { exact Hname. }
    wps_bind. iApply wp_call_bind.
    iApply ("Hslot" with "[$Hm $Hfield]"). iIntros "[Hm Hfield]". simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hsecond"). iIntros (v) "[-> Hb]".
    iPoseProof ("Hcall" with "[Hfield]") as "Hrun"; first by iRight.
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv HΦ]".
    destruct Hv as [q Hv]. destruct (ptr_layout _ _ Hv) as [Hval Hcast].
    iApply (wps_store _ _ _ PtrOp with "Hr"); first done. iIntros (Hr) "Hr".
    wps_bind. iApply (wp_deref with "Hr"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Hr". rewrite Hcast. iApply wps_return.
    iApply ("Hnext" with "[Ha] Hb [Hm] [Hr] HΦ").
    - by iApply (forget_pointer with "Ha").
    - by iApply (forget_pointer with "Hm").
    - iExists v. by iFrame.
  Qed.
End Probe.
