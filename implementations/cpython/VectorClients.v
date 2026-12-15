From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Binary Reference VectorCall.
From SnakeEyes.CPython Require Import Thread ExceptionCode CheckCallFrame CheckCall
  VectorCountCode VectorFields VectorDispatch VectorBridge VectorExport.
From SnakeEyes.Examples.VectorCall Require Import Code Proof.

Section Clients.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable t tls : loc.
  Variable resolve : W -> Id -> option addr.
  Variable checker : check_symbols.
  Variable class : W -> E -> loc.
  Local Notation api := (vector_api m runtime receiver owned address).

  Definition vector_implementation : iProp Σ :=
    (fntbl_entry (vc_get env) (impl__PyThreadState_GET tls) ∗ thread_access runtime tls t ∗
      fntbl_entry (vc_dispatch env) (vector_dispatch_body env) ∗
      vector_inline_entries env ∗ fntbl_entry (vc_count env) impl__PyVectorcall_NARGS ∗
      fntbl_entry (vc_check env) (check_body checker) ∗
      check_entries runtime class checker t (vc_type env) ∗ check_live runtime owned ∗
      vector_target_access m runtime receiver resolve ∗
      vector_callbacks m runtime receiver owned address resolve ∗
      vector_fallback m runtime receiver owned address env t resolve)%I.

  Lemma wp_vector_implementation :
    vector_implementation -∗ thread_get runtime (vc_get env) t ∗
      vector_tstate_spec m runtime receiver owned address t (vc_dispatch env).
  Proof.
    iIntros "(Hget & Htls & Hdispatch & Hinline & Hcount & Hcheck & Hentries & Hlive &
      Htarget & Hcallbacks & Hfallback)".
    iSplitL "Hget Htls"; first by iApply (wp__PyThreadState_GET with "Hget Htls").
    iPoseProof (link_vector_dispatch runtime owned env t class checker (vc_type env)
      with "Hdispatch Hinline Hcount Hcheck Hentries Hlive") as "Hdispatch".
    by iApply (wp_vector_tstate with "Hdispatch Htarget Hcallbacks Hfallback").
  Qed.

  Lemma wp_vector_api fn :
    fntbl_entry fn (vector_body env) -∗ vector_implementation -∗ api FunctionEntry fn.
  Proof.
    iIntros "Hfn Hlib". iDestruct (wp_vector_implementation with "Hlib") as "[Hget Hcall]".
    by iApply (wp_PyObject_Vectorcall with "Hfn Hget Hcall").
  Qed.

  Theorem wp_direct_vector_client client fn :
    fntbl_entry client (impl_client_direct fn) -∗ fntbl_entry fn (vector_body env) -∗
    vector_implementation -∗ api FunctionEntry client.
  Proof.
    iIntros "Hclient Hfn Hlib".
    iPoseProof (wp_vector_api with "Hfn Hlib") as "Hapi".
    by iApply (wp_vector _ _ _ _ _ FunctionEntry client fn with "Hclient Hapi").
  Qed.

  Theorem wp_single_vector_client client fn p f x w :
    live (heap_of m w) x ->
    fntbl_entry client (impl_client_one fn) -∗ fntbl_entry fn (vector_body env) -∗
    vector_implementation -∗ receiver p f -∗ live_argument receiver (address x) (Some x) -∗
    runtime w None -∗
    WP call_pair client p (address x) {{ r, receiver p f ∗
      live_argument receiver (address x) (Some x) ∗
      object_post runtime owned (direct m f (VectorArgs [x] []) w) r }}.
  Proof.
    iIntros (Hx) "Hclient Hfn Hlib Hp Hx Hw".
    iPoseProof (wp_vector_api with "Hfn Hlib") as "Hapi".
    by iApply (wp_one m runtime receiver owned address client fn p f x w Hx with "Hclient Hapi Hp Hx Hw").
  Qed.
End Clients.
