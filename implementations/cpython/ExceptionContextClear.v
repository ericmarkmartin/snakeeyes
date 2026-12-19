From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership CountedGraph RegisteredRoots.
Require SnakeEyes.Iris.ContextField.
From SnakeEyes.CAPI Require Import Unary Binary Reference HandleTable HandleDrop ContextField.
From SnakeEyes.CPython Require Import ReferenceWrappers ReleaseCode ExceptionFieldPromote ExceptionContextDrop ExceptionContextState
  ExceptionContextRead ExceptionContextWrite ExceptionContextGuard.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Proof.

Section Clear.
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


  (* The getter result protects the field during removal. The caller's
     original ledger then determines whether releasing it can run a
     destructor. The two decrements can target one and the same word. *)
  Lemma context_acquired w t rs err :
    context_protected site m outside (get w) t (register rs (get w)) err.
  Proof.
    intros x Hx. left. rewrite register_indicator Hx /register. multiset_solver.
  Qed.

  Theorem wp_context_clear client reader writer drop e cast xdec dealloc w t rs err (Q : iProp Σ) :
    get t = None ->
    fntbl_entry client (impl_client_clear_context reader writer drop) -∗
    exception_reads (Link ContextLink) reader e -∗ context_writes writer cast xdec dealloc -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗
    receiver -∗ current w rs err -∗
    (context_final γ η site m tab outside dealloc (get w) t rs err Q ∧
      (current t rs err -∗ Q)) -∗
    WP call_ptr client self {{ _, receiver ∗ Q }}.
  Proof.
    iIntros (Ht) "Hclient Hread (#Hapi & #Hcast & #Hdrop) Hrelease Hself Hw Hnext".
    iApply (Proof.wp_client_clear_context_body with "Hclient").
    iPoseProof (wp_PyException_GetContext γ η site m tab outside _ _ _ _ _
      with "Hread Hself Hw") as "Hget".
    iApply (wp_wand with "Hget"). iIntros (v) "(Hself & Hv & Hw)".
    iEval (rewrite context_optional) in "Hv". iDestruct "Hv" as "[%Hv Hheld]".
    iSplit; first by iPureIntro; eauto.
    iPoseProof (wp_context_protected site m outside γ η tab writer cast xdec dealloc
      w t (register rs (get w)) err None (val_of_loc NULL_loc)
      Ht (context_acquired _ _ _ _) with "[$Hapi $Hcast $Hdrop] [] Hw") as "Hclear".
    { iPureIntro. apply val_to_of_loc. }
    iApply (wp_wand with "Hclear"). iIntros (_) "Hw".
    iApply (wp_reference_void _ _ _ _ _ Hv with "Hrelease").
    iPoseProof (wp_context_drop γ η site m tab outside xdec dealloc t rs err _ _ Q
      Hv with "Hdrop Hheld Hw Hnext") as "Hrun".
    iApply (wp_wand with "Hrun"). by iIntros (_) "$".
  Qed.

  Corollary wp_context_clear_protected client reader writer drop e cast xdec dealloc w t rs err :
    get t = None -> context_protected site m outside (get w) t rs err ->
    fntbl_entry client (impl_client_clear_context reader writer drop) -∗
    exception_reads (Link ContextLink) reader e -∗ context_writes writer cast xdec dealloc -∗
    fntbl_entry drop (impl_Py_DecRef xdec) -∗ receiver -∗ current w rs err -∗
    WP call_ptr client self {{ _, receiver ∗ current t rs err }}.
  Proof.
    iIntros (Ht Hsafe) "Hclient Hread Hwrite Hrelease Hself Hw".
    iApply (wp_context_clear _ _ _ _ _ _ _ _ _ _ _ _ _ Ht
      with "Hclient Hread Hwrite Hrelease Hself Hw").
    iSplit; last by iIntros "$". by iApply context_no_final.
  Qed.
End Clear.
