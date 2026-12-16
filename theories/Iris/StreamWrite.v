From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text StringBuffers SysObjects SysOutput
  FormatStream.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods LengthConversion StreamRoute.

Section Write.
  Context {Σ : gFunctors} {W O B E : Type}.
  Variable m : output_model W O E.
  Variable channel : stream.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation status := (api_result unit E).

  Variable write : O -> binding Σ O (api_result O E).
  Variable drop : binding Σ O unit.

  Definition write_spec :=
    (□ ∀ file msg w, hold file -∗ hold msg -∗ runtime w None -∗
      run_effect runtime (write file) msg (SysOutput.write m file msg) w
        (λ out _, hold file ∗ hold msg ∗ success_refs hold out))%I.

  (* The return value of write is ignored. It may itself have a
     finalizer, and it can alias either argument. *)
  Definition transmit file : binding Σ O status :=
    chain_binding (write file) (cleanup_binding (pure_binding (λ _ : O, tt)) drop).

  Theorem transmit_ready :
    write_spec -∗ drop_value_spec runtime hold (SysObjects.release (sys m)) drop -∗
    transmit_spec m runtime hold transmit.
  Proof.
    iIntros "#Hwrite #Hdrop !>" (file msg w) "Hfile Hmsg Hw".
    iApply (run_chain with "(Hwrite Hfile Hmsg Hw)").
    - by iIntros (e mid _) "[$ [$ _]]".
    - iIntros (result mid _) "(Hfile & Hmsg & Hresult) Hw".
      iApply (run_wand with "(Hdrop Hresult Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after.
      iFrame. iPureIntro. by exists mid.
  Qed.

  Variable buffers : buffer_model W O B E.
  Variable window : B -> text -> iProp Σ.
  Variable cache : binding Σ O (api_result (B * text) E).
  Variable write_raw : binding Σ B status.

  (* Borrow bytes from the message until fputs returns. An error
     while acquiring the view returns its root directly. *)
  Definition cache_post msg (out : api_result (B * text) E) : iProp Σ :=
    match out with
    | Returned (ptr,data) => (window ptr data ∗ (window ptr data -∗ hold msg))%I
    | Raised _ => hold msg
    end.
  Definition cache_spec :=
    (□ ∀ msg w, hold msg -∗ runtime w None -∗
      run_effect runtime cache msg (utf8_view buffers msg) w (λ out _, cache_post msg out))%I.
  Definition raw_spec :=
    (□ ∀ ptr data w, window ptr data -∗ runtime w None -∗
      run_effect runtime write_raw ptr (raw m channel (c_prefix data)) w
        (λ _ _, window ptr data))%I.

  Definition recover : binding Σ O status :=
    chain_binding cache (dispatch (λ pair, invoke write_raw pair.1 finish)).

  Theorem recover_ready :
    cache_spec -∗ raw_spec -∗
    recover_spec runtime hold (fallback_bytes m buffers channel) recover.
  Proof.
    iIntros "#Hcache #Hraw !>" (msg w) "Hmsg Hw".
    iApply (run_chain with "(Hcache Hmsg Hw)").
    - by iIntros (e mid _) "$".
    - iIntros ([ptr data] mid _) "[Hview Hback] Hw".
      iPoseProof ("Hraw" with "Hview Hw") as "H".
      iApply (run_effect_wand with "H"). iIntros (out after _) "Hview". by iApply "Hback".
  Qed.
End Write.
