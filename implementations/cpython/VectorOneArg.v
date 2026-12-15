From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary Stack Reference VectorCount.
From SnakeEyes.CPython Require Import ReferenceCounts Thread ThreadCounts CheckCallFrame
  VectorFields VectorDispatchFrame VectorDispatch VectorBridge VectorExport VectorCounts VectorMethodCounts
  VectorOneFrame VectorOneDispatch.

Local Open Scope string_scope.

Section Stack.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable env : vector_symbols.
  Variable t : loc.

  Lemma wp_onearg_setup api p q w (Φ : val -> iProp Σ) :
    fntbl_entry api (onearg_body env) -∗ thread_get runtime (vc_get env) t -∗
    runtime w None -∗
    (∀ s bytes raw, ⌜val_to_Z raw u64 = Some (encode_count 1 true)⌝ -∗
      oa_array s bytes q -∗ runtime w None -∗
      WP vector_invoke (vc_dispatch env) t p (oa_values s) raw NULL_loc {{ r,
        oa_array s bytes q ∗ Φ r }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hget Hw Hdispatch".
    iApply (wp_oa_frame with "Hfn"). iIntros (frame Ha Hb) "Ha Hb Hargs Hstack Ht Hn".
    va_jump. iApply (wps_oa_init _ _ _ _ _ _ _ Hb with "Hstack Hargs Hb").
    iIntros (bytes Hargs) "Hargs Hb Hstack Hrestore".
    iApply (wps_get_thread with "Hget Hw Ht"). iIntros (Ht) "Ht Hw".
    wps_bind. iApply wp_onearg_count. iIntros (raw Hraw).
    iApply (wps_store _ _ _ (IntOp u64) with "Hn"); first exact (val_to_Z_length _ _ _ Hraw).
    iIntros (Hn) "Hn". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hargs with "Hargs"). iIntros "Hargs".
    iApply (wp_int_local _ _ _ _ _ Hn Hraw with "Hn"). iIntros "Hn". iApply @wp_value.
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hargs with "Hargs") as "Hargs".
    iPoseProof (forget_int _ _ _ _ Hn Hraw with "Hn") as "Hn".
    iApply (wp_wand with "(Hdispatch [] Hstack Hw)"); first done.
    iIntros (v) "[Hstack Hpost]".
    iDestruct ("Hrestore" with "Hstack") as "Hstack". iApply wps_return. by iFrame.
  Qed.
End Stack.

Section OneArg.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable t : loc.
  Variable resolve : W -> Id -> option addr.
  Local Notation arg x := (live_argument receiver (address x) (Some x)).

  Theorem wp_PyObject_CallOneArg api p f x w :
    live (heap_of m w) x ->
    fntbl_entry api (onearg_body env) -∗ thread_get runtime (vc_get env) t -∗
    vd_entries runtime owned env t -∗ vector_target_access m runtime receiver resolve -∗
    onearg_callbacks m runtime receiver owned address resolve -∗
    vector_fallback m runtime receiver owned address env t resolve -∗
    receiver p f -∗ arg x -∗ runtime w None -∗
    WP call_pair api p (address x) {{ v, receiver p f ∗ arg x ∗
      object_post runtime owned (direct m f (VectorArgs [x] []) w) v }}.
  Proof.
    iIntros (Hlive) "Hfn Hget Hentries Haccess Hcallbacks Hfallback Hp Hx Hw".
    iApply (wp_onearg_setup with "Hfn Hget Hw").
    iIntros (s bytes raw Hraw) "Hstack Hw".
    iPoseProof (wp_onearg_dispatch m runtime receiver owned address env t resolve p f x
      s bytes raw w Hlive Hraw with "Hentries Haccess Hcallbacks Hfallback Hp Hx Hstack Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). by iIntros (v) "($ & $ & $ & $)".
  Qed.
End OneArg.

Section Counted.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {K S E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable instance : E -> Id.
  Variable tls t : loc.
  Variable rest : heap -> iProp Σ.
  Variable m : vector_model heap Id K S E.
  Variable resolve : heap -> Id -> option addr.
  Variable env : vector_symbols.
  Variable checker : check_symbols.
  Local Notation state := (thread_rest γ ptr instance tls t rest).
  Local Notation runtime := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation class := (exception_address ptr instance).
  Local Notation owned := (counted_owned γ ptr).

  Theorem wp_counted_onearg api p f x w :
    (forall h z, live h z -> live (heap_of m h) z) ->
    fntbl_entry api (onearg_body env) -∗ vector_code tls env checker -∗
    vector_table_access ptr rest m resolve -∗ onearg_callbacks m runtime owned owned ptr resolve -∗
    vector_fallback m runtime owned owned ptr env t resolve -∗
    owned p f -∗ owned (ptr x) x -∗ runtime w None -∗
    WP call_pair api p (ptr x) {{ v, owned p f ∗ owned (ptr x) x ∗
      object_post runtime owned (direct m f (VectorArgs [x] []) w) v }}.
  Proof.
    iIntros (Hgraph) "Hfn (Hget & Hdispatch & #Hinline & Hcount & Hcheck & Hoccurred)
      Hfields Hcallbacks Hfallback Hp Hx Hw".
    iPoseProof "Hinline" as "#Hcopy". iDestruct "Hcopy" as "(_ & _ & #Htype & _)".
    iPoseProof (counted_thread_access γ ptr outside instance tls t rest) as "Htls".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "Hget".
    iPoseProof (link_vector_dispatch runtime owned env t class checker (vc_type env)
      with "Hdispatch Hinline Hcount Hcheck [Hoccurred] []") as "Hentries".
    { iFrame "Hoccurred Htype". iApply counted_indicator_access. }
    { iApply counted_check_live. }
    iPoseProof (counted_vector_locations γ ptr outside state m Hgraph) as "#Hloc".
    iDestruct ("Hloc" with "Hx Hw") as %(_ & Hnz & Hlive).
    iPoseProof (thread_vector_fields γ ptr instance tls t rest m resolve with "Hfields") as "Hfields".
    iPoseProof (counted_vector_access γ ptr outside state m resolve with "Hfields") as "Haccess".
    iPoseProof (wp_PyObject_CallOneArg _ _ _ _ _ _ _ _ _ _ _ _ _ Hlive with
      "Hfn Hget Hentries Haccess Hcallbacks Hfallback Hp [$Hx] Hw") as "H"; first done.
    iApply (wp_wand with "H"). by iIntros (v) "($ & [_ $] & $)".
  Qed.
End Counted.
