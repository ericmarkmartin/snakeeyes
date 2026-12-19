From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextActions ContextCases
  ExceptionFields ArgsFinalizer ArgumentSwap ArgumentOrder.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary HandleTable.
From SnakeEyes.CPython Require Import ReferenceCode ReleaseCode Retain LimitedRetain
  ExceptionFieldPromote ExceptionArgsWrite ExceptionExactFields ExactRoots
  ArgumentDropPlan ArgumentExactFields ArgumentCallbackPlan ArgumentCallbackRows.
From SnakeEyes.Examples.ArgumentSwap Require Import Proof.
Require SnakeEyes.Examples.ArgumentSwap.Code.

Section Replace.
  Context `{!refinedcG Σ}.

  (* Resolve the macro expansion from this exact client translation.
     The two internal symbols are private to the Limited API header. *)
  Definition replace_entries callback get set drop inc :=
    (∃ retain header abi,
      fntbl_entry callback (Code.impl_client_replace_args get set drop retain) ∗
      fntbl_entry retain (Code.impl__Py_NewRef header) ∗
      fntbl_entry header (Code.impl_Py_INCREF abi) ∗
      fntbl_entry abi (impl__Py_IncRef inc))%I.

  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation row := (argument_cell tab).
  Local Notation state := (callback_state γ η tab).

  (* The saved getter protects the replacement across the nested
     setter. The spare becomes an independently owned field before
     the client releases its own copy. *)
  Theorem wp_replace_args callback get set drop code cast inc xdec dealloc order :
    replace_entries callback get set drop inc -∗
    exception_reads Args get code -∗ args_writes set cast inc xdec dealloc -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗
    row published -∗ state published (callback_base order) -∗
    WP call_pair callback (ptr src) (ptr spare) {{ _,
      row disposed ∗ state disposed (callback_base order) }}.
  Proof.
    iIntros "(%retain & %header & %abi & Hfn & Hretain & Hheader & Habi)
      Hget #Hset #Hdrop Hrow Hw".
    iPoseProof "Hset" as "(_ & _ & #Hinc & #Hdec)".
    iApply (wp_replace_body with "Hfn").
    iPoseProof (wp_exact_field γ η argument_outside argument_fixed tab get code (ptr src)
      Args active published (callback_base order) None target target_present (callback_get order)
      with "Hget Hrow Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(-> & Hrow & Hheld & Hw)".
    iSplit; first by iPureIntro; eexists; apply val_to_of_loc.
    iMod (record_step γ η tab published seen (callback_held order) eq_refl with "Hw") as "Hw".
    iApply (wp_limited_reference retain header abi inc with "[$Hretain $Hheader $Habi $Hinc]").
    iApply (can_retain_mono with "[Hw]").
    { by iApply (exact_acquire γ η argument_outside argument_fixed ptr active seen
        (callback_held order) None spare spare_present (callback_retain order) with "Hw"). }
    iIntros "[Hcopy Hw]". iSplit; first by iPureIntro; eexists; apply val_to_of_loc.
    iPoseProof (wp_exact_set_args γ η argument_outside argument_fixed tab site slot set cast
      inc xdec dealloc seen assigned (callback_copy order) None spare target eq_refl eq_refl
      (callback_set order) (callback_displaced order) with "Hset Hrow Hcopy Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "(Hrow & Hcopy & Hw)".
    iPoseProof (wp_callback_drop γ η tab drop xdec dealloc assigned (callback_held order)
      spare (callback_return order) with "Hdrop Hdec Hcopy Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "Hw".
    iPoseProof (wp_callback_drop γ η tab drop xdec dealloc returned (callback_base order)
      target (callback_dispose order) with "Hdrop Hdec Hheld Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.
End Replace.
