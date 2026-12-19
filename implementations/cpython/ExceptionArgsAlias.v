From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionFields CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Forward HandleTable ExceptionSlot.
From SnakeEyes.CPython Require Import ReleaseCode ReferenceWrappers ExceptionFieldPromote
  ExceptionSlotState ExceptionSlotPointer ExceptionSlotDrop ExceptionSlotGuard ExceptionArgsWrite.
From SnakeEyes.Examples.Fields Require Import Code.

Section Alias.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab).
  Local Notation old w := (args m w src).
  Local Notation row := (pointer_row site m Args tab).
  Local Notation physical := (slot_physical site m Args tab outside row).
  Local Notation current := (ExceptionSlot.state γ η site m Args physical).
  Local Notation own x := (ExceptionSlot.owned γ tab (λ _, emp%I) (ptr x) x).

  Lemma wp_args_same api cast inc xdec dealloc w rs err :
    args_writes api cast inc xdec dealloc -∗ own (old w) -∗ current w rs err -∗
    WP call_pair api (ptr src) (ptr (old w)) {{ _, own (old w) ∗ current w rs err }}.
  Proof.
    iIntros "Hwrite Hx Hw".
    iApply (wp_args_commit γ η site m tab outside api cast inc xdec dealloc
      w w rs err (old w) _ eq_refl with "Hwrite Hx Hw").
    iSplit; last by iIntros "$".
    iApply slot_no_final. apply (slot_reinstalled site m Args outside w).
  Qed.

  (* Read the tuple, pass the same pointer back as a borrowed setter
     argument, then release the getter result. Both drops are guarded
     by the installed edge, including the last one after the call. *)
  Theorem wp_args_alias fetch put drop reader writer e cast inc xdec dealloc w rs err :
    fntbl_entry fetch (impl_client_args reader) -∗
    fntbl_entry put (impl_client_set_args writer) -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗
    exception_reads Args reader e -∗ args_writes writer cast inc xdec dealloc -∗
    own src -∗ current w rs err -∗
    WP call_ptr fetch (ptr src) {{ v,
      ⌜v = val_of_loc (ptr (old w))⌝ ∗
      WP Call (Val put) [Val (ptr src); Val v] {{ _,
        WP Call (Val drop) [Val v] {{ _, own src ∗ current w rs err }} }} }}.
  Proof.
    iIntros "Hfetch Hput Hrelease Hread (#Hapi & #Hcast & #Hinc & #Hdrop) Hself Hw".
    iApply (wp_forward_ptr with "Hfetch").
    iPoseProof (wp_pointer_read site m Args tab γ η outside reader e w rs err
      with "Hread Hself Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hself & Hx & Hw)".
    iEval (rewrite slot_optional) in "Hx". iDestruct "Hx" as "[%Hv Hx]".
    change (val_to_loc v = Some (ptr (old w))) in Hv.
    destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; last first.
    { exfalso. apply (nonnull tab (old w)). by rewrite Hnull. }
    iSplit; first done.
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] put writer
      [val_of_loc (ptr src); val_of_loc (ptr (old w))] with "Hput");
      [check_forwarder|check_arguments|].
    iPoseProof (wp_args_same writer cast inc xdec dealloc w _ err
      with "[$Hapi $Hcast $Hinc $Hdrop] [Hx] Hw") as "Hrun"; first by iFrame.
    iApply (wp_wand with "Hrun"). iIntros (_) "[(_ & Hx & _) Hw]".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc _) with "Hrelease").
    iPoseProof (wp_slot_drop γ η site m Args tab outside row xdec dealloc w rs err
      (Some (old w)) _ (current w rs err) (val_to_of_loc _) with "Hdrop Hx Hw []") as "Hrun".
    { iSplit; last by iIntros "$".
      iApply slot_no_final. apply (slot_reinstalled site m Args outside w). }
    iApply (wp_wand with "Hrun"). by iIntros (_) "$".
  Qed.
End Alias.
