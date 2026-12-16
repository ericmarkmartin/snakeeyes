From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI.
From SnakeEyes.Iris Require Import Contract ThreadAPI.
From SnakeEyes.CAPI Require Import Binding Unary Nullary ThreadAPI.
From SnakeEyes.CPython Require Import Fields Thread GCInterpreter ThreadGet ThreadInfoCode
  ThreadInfo ThreadInterpreter.

Section Queries.
  Context {W I : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable runtime : W -> iProp Σ.
  Variable handles : state_handles T I.
  Local Notation addr := (thread_address handles).
  Local Notation owner := (interpreter_address handles).

  (* Attachment justifies a read of this worker's TLS. Usability
     justifies reading fields of the specified state, even when that
     state differs from the one in TLS. Each loan closes before return. *)
  Definition attached_access (P : T -> I -> iProp Σ) : iProp Σ :=
    (□ ∀ t i w, ⌜attached_thread model worker t i w⌝ -∗
       runtime w -∗ P t i ∗ (P t i -∗ runtime w))%I.

  Definition usable_access (P : T -> I -> iProp Σ) : iProp Σ :=
    (□ ∀ current t i w, ⌜attached_thread model worker current i w⌝ -∗
       ⌜usable_thread model worker t i w⌝ -∗ runtime w -∗
       P t i ∗ (P t i -∗ runtime w))%I.

  Definition current_state_access tls := attached_access (λ t _,
    thread_cell tls (addr t) ∗ loc_in_bounds (addr t) 0)%I.
  Definition current_interp_access tls := attached_access (λ t i,
    thread_cell tls (addr t) ∗ interpreter_field (addr t) (owner i) ∗ loc_in_bounds (owner i) 0)%I.
  Definition owner_access := usable_access (λ t i, interpreter_field (addr t) (owner i)).
  Definition state_number_access := usable_access (λ t _, state_id (addr t) (state_number model t)).
  Definition interp_number_access := usable_access (λ _ i, interp_id (owner i) (interpreter_number model i)).

  Lemma wp_attached_thread api tls :
    current_entries api tls -∗ current_state_access tls -∗
    thread_api model worker runtime handles api.
  Proof.
    iIntros "#Hfn #Hopen !>" (t i w Hattached) "Hw".
    iDestruct ("Hopen" $! t i w Hattached with "Hw") as "[[Htls #Ht] Hclose]".
    iPoseProof (wp_PyThreadState_Get with "Hfn Ht Htls") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[-> Htls]".
    iSplit; last by iApply ("Hclose" with "[$Htls $Ht]").
    iPureIntro. split; [apply val_to_of_loc|apply thread_nonzero].
  Qed.

  Lemma wp_attached_interpreter api tls :
    interpreter_entries api tls -∗ current_interp_access tls -∗
    interpreter_api model worker runtime handles api.
  Proof.
    iIntros "#Hfn #Hopen !>" (t i w Hattached) "Hw".
    iDestruct ("Hopen" $! t i w Hattached with "Hw") as "[(Htls & Hfield & #Hi) Hclose]".
    iPoseProof (wp_PyInterpreterState_Get with "Hfn Hi Htls Hfield") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(-> & Htls & Hfield)".
    iSplit; last by iApply ("Hclose" with "[$Htls $Hfield $Hi]").
    iPureIntro. split; [apply val_to_of_loc|apply interpreter_nonzero].
  Qed.

  Lemma wp_state_owner api :
    fntbl_entry api impl_PyThreadState_GetInterpreter -∗ owner_access -∗
    thread_owner_api model worker runtime handles api.
  Proof.
    iIntros "#Hfn #Hopen !>" (current t i w Hattached Husable) "Hw".
    iDestruct ("Hopen" $! current t i w Hattached Husable with "Hw") as "[Hfield Hclose]".
    iPoseProof (wp_PyThreadState_GetInterpreter with "Hfn Hfield") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[-> Hfield]".
    iSplit; last by iApply "Hclose".
    iPureIntro. split; [apply val_to_of_loc|apply interpreter_nonzero].
  Qed.

  Lemma wp_state_number api :
    fntbl_entry api impl_PyThreadState_GetID -∗ state_number_access -∗
    thread_id_api model worker runtime handles api.
  Proof.
    iIntros "#Hfn #Hopen !>" (current t i w Hattached Husable) "Hw".
    iDestruct ("Hopen" $! current t i w Hattached Husable with "Hw") as "[Hid Hclose]".
    iPoseProof (wp_PyThreadState_GetID with "Hfn Hid") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hid]". by iApply "Hclose".
  Qed.

  Lemma wp_interpreter_number api exc msg set :
    fntbl_entry api (impl_PyInterpreterState_GetID exc msg set) -∗ interp_number_access -∗
    interpreter_id_api model worker runtime handles api.
  Proof.
    iIntros "#Hfn #Hopen !>" (current t i w Hattached Husable) "Hw".
    iDestruct ("Hopen" $! current t i w Hattached Husable with "Hw") as "[Hid Hclose]".
    iPoseProof (wp_PyInterpreterState_GetID with "Hfn Hid") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hid]". by iApply "Hclose".
  Qed.
End Queries.
