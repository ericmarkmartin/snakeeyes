From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership CountedGraph OperatorPhase.
Require SnakeEyes.Iris.RegisteredPut.
Require SnakeEyes.Iris.ContextField.
From SnakeEyes.CAPI Require Import Unary Binary Reference HandleTable HandleDrop ContextField.
From SnakeEyes.CPython Require Import ReleaseCode ExceptionFieldPromote SuspendedIndicator
  ExceptionContextClear ExceptionContextState
  ExceptionContextRead ExceptionContextWrite ExceptionContextGuard.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Protect.

Section Protect.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation self := (address tab src).
  Local Notation get := (Iris.ContextField.context site m).
  Local Notation physical := (context_physical site m tab outside).
  Local Notation current := (ContextField.state γ η site m physical).
  Local Notation own := (ContextField.owned γ tab (λ _, emp%I)).
  Local Notation receiver := (own self src).


  Local Notation held := (accepted_ref (root γ)).
  Local Notation pool w := (ContextEdge.heap site (get w)).
  Local Notation indicator := (indicator_cells (at_pointer tab (λ _, emp%I))).

  (* The context and both halves of every count word remain unchanged.
     Only the partition between caller roots and the indicator varies. *)
  Lemma context_indicator_transfer w rs old new :
    current w (register rs new) old -∗ held new ==∗
    held old ∗ current w (register rs old) new.
  Proof.
    iIntros "[[Hw Hrecord] Hphysical] Hnew".
    iMod (RegisteredPut.transfer γ (pool w) η w rs old new with "Hw Hnew") as "[$ Hw]".
    iModIntro. iFrame "Hw Hrecord".
    have Heq : with_indicator (register rs new) old = with_indicator (register rs old) new.
    { destruct old, new; simpl; multiset_solver. }
    by rewrite /context_physical Heq.
  Qed.

  (* Save the raised exception across a nested clear. The caller can
     establish protection using the saved root itself, even if no
     other handle besides that field refers to the exception. *)
  Theorem wp_context_protected_clear client take clear put reader writer drop e cast xdec dealloc
      tls thread w t rs err :
    get t = None -> context_protected site m outside (get w) t rs err ->
    fntbl_entry client (impl_client_protected_clear take put clear) -∗
    suspend_entries tls take put xdec -∗
    fntbl_entry clear (impl_client_clear_context reader writer drop) -∗
    exception_reads (Link ContextLink) reader e -∗ context_writes writer cast xdec dealloc -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗
    indicator tls thread err -∗ receiver -∗ current w rs err -∗
    WP call_ptr client self {{ _, indicator tls thread err ∗ receiver ∗ current t rs err }}.
  Proof.
    iIntros (Ht Hguard) "Hfn Hentries Hclear Hread Hwrite Hdrop Hthread Hself Hw".
    iApply (Protect.wp_client_protected_clear_body with "Hfn").
    iApply (wp_suspend_indicator with "Hentries Hthread"). iIntros "Hthread".
    iMod (context_indicator_transfer w rs err None with "Hw []") as "[Hsaved Hw]"; first done.
    iPoseProof (wp_context_clear_protected γ η site m tab outside _ _ _ _ _ _ _ _
      w t (register rs err) None Ht Hguard with "Hclear Hread Hwrite Hdrop Hself Hw") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (_) "[Hself Hw]".
    iMod (context_indicator_transfer t rs None err with "Hw Hsaved") as "[_ Hw]".
    by iFrame.
  Qed.

  Corollary wp_clear_saved_context client take clear put reader writer drop e cast xdec dealloc
      tls thread w t rs :
    get t = None ->
    fntbl_entry client (impl_client_protected_clear take put clear) -∗
    suspend_entries tls take put xdec -∗
    fntbl_entry clear (impl_client_clear_context reader writer drop) -∗
    exception_reads (Link ContextLink) reader e -∗ context_writes writer cast xdec dealloc -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗
    indicator tls thread (get w) -∗ receiver -∗ current w rs (get w) -∗
    WP call_ptr client self {{ _, indicator tls thread (get w) ∗ receiver ∗ current t rs (get w) }}.
  Proof.
    intros Ht. apply wp_context_protected_clear; first done.
    exact (context_acquired site m outside w t rs None).
  Qed.
End Protect.
