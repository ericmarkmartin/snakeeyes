From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Exception.
From SnakeEyes.CPython Require Import ReleaseCode ExceptionCode Thread Raised ThreadClients.

Section Suspend.
  Context `{!refinedcG Σ}.
  Context {E : Type}.
  Variable owned : loc -> E -> iProp Σ.
  Variable tls t : loc.

  (* A projection of a fixed native thread. The ownership predicate
     can include an indicator root or leave its accounting to a
     separate graph. The callback receives the cleared field itself. *)
  Definition indicator_cells err := (thread_cell tls t ∗ pending_ref owned t err)%I.
  Local Notation runtime := (λ _ : unit, indicator_cells).

  Lemma indicator_tls : ⊢ thread_access runtime tls t.
  Proof. iIntros "!>" (u err) "[$ Hpending] $". done. Qed.

  Lemma indicator_pending : ⊢ pending_access runtime owned t.
  Proof. iIntros "!>" (u err) "[Htls $]". by iIntros (fresh) "$". Qed.

  Definition suspend_entries take put xdec :=
    (∃ get save install dec,
      fntbl_entry get (impl__PyThreadState_GET tls) ∗
      fntbl_entry take (impl_PyErr_GetRaisedException save get) ∗
      fntbl_entry save impl__PyErr_GetRaisedException ∗
      fntbl_entry put (impl_PyErr_SetRaisedException install get) ∗
      fntbl_entry install (impl__PyErr_SetRaisedException xdec) ∗
      fntbl_entry xdec (impl_Py_XDECREF dec))%I.

  (* The suspended reference remains distinct from any roots held by
     the callback. Since the callback returns with a clear indicator,
     the final Py_XDECREF takes its NULL branch. *)
  Theorem wp_suspend_indicator take put xdec err action (Q : iProp Σ) :
    suspend_entries take put xdec -∗ indicator_cells err -∗
    (indicator_cells None -∗ WP action {{ _, indicator_cells None ∗ Q }}) -∗
    WP Call (Val take) [] {{ v, ⌜is_Some (val_to_loc v)⌝ ∗
      WP action {{ _, WP Call (Val put) [Val v] {{ _, indicator_cells err ∗ Q }} }} }}.
  Proof.
    iIntros "Hentries Hcells Haction".
    iDestruct "Hentries" as (get save install dec) "(Ht & Htake & Hsave & Hput & Hinstall & Hx)".
    iPoseProof (wp__PyThreadState_GET runtime _ _ t with "Ht []") as "#Hget"; first iApply indicator_tls.
    iPoseProof indicator_pending as "#Haccess".
    iPoseProof (wp_PyErr_GetRaisedException with "Htake Hsave Hget Haccess") as "#Hread".
    iPoseProof ("Hread" $! () err with "Hcells") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (v) "[Hsaved Hcells]". iSplit; first by iApply (exception_location with "Hsaved").
    iApply (wp_wand with "(Haction Hcells)"). iIntros (_) "[Hcells HQ]".
    iPoseProof (wp_install_first runtime owned _ _ _ _ _ _ () err v
      with "Hput Hinstall Hx Hget Haccess Hsaved Hcells") as "Hrun".
    iApply (wp_wand with "Hrun"). by iIntros (_) "$".
  Qed.
End Suspend.
