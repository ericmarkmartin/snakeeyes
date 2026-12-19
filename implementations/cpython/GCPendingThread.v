From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Exception PendingAction.
From SnakeEyes.CPython Require Import ExceptionCode Thread Raised ThreadClients
  GCControlCode GCControlState GCControl GCCollectFrame GCCollect.

Section Thread.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable e : control_env.
  Variable d : collect_env.
  Variable t interp : loc.
  Variable rest : bool -> W -> iProp Σ.
  Variable owned : loc -> E -> iProp Σ.
  Local Notation runtime := (gc_runtime e t interp (cycle_heap t rest owned)).

  Lemma cycle_thread : ⊢ thread_access runtime (gc_tls e) t.
  Proof.
    iIntros "!>" (s err) "((Hbounds & $ & Hi) & Hcell & Hw)".
    iIntros "Htls". by iFrame.
  Qed.

  (* The public wrappers and the collector use the same thread,
     private exception helpers and nullable release implementation. *)
  Definition raised_entries take put :=
    (fntbl_entry take (impl_PyErr_GetRaisedException (save_error d) (current_thread e)) ∗
     fntbl_entry put (impl_PyErr_SetRaisedException (restore_error d) (current_thread e)))%I.

  Lemma wp_cycle_raised take put xdec dec :
    fntbl_entry (current_thread e) (impl__PyThreadState_GET (gc_tls e)) -∗
    saved_indicator_entries d xdec dec -∗ raised_entries take put -∗
    get_raised_spec runtime owned take ∗ install_first runtime owned put.
  Proof.
    iIntros "#Hthread (#Hsave & #Hinstall & #Hx) [#Htake #Hput]".
    iPoseProof (wp__PyThreadState_GET runtime _ _ t with "Hthread []") as "#Htls";
      first iApply cycle_thread.
    iPoseProof (cycle_pending e t interp rest owned) as "#Hpending".
    iSplit.
    - by iApply (wp_PyErr_GetRaisedException with "Htake Hsave Htls Hpending").
    - iIntros "!>" (w err v) "Hv Hs".
      by iApply (wp_install_first with "Hput Hinstall Hx Htls Hpending Hv Hs").
  Qed.
End Thread.
