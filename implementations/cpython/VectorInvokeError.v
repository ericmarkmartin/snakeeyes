From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Calls VectorCall.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Exception Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode ReleaseCounts
  ExceptionCode ThreadCounts ThreadClients CheckCallFrame VectorFields VectorBridge
  VectorClients VectorMethodCounts VectorNoArgs.
From SnakeEyes.Examples.Calls Require Import Code Proof.

Definition vector_indicator env checker :=
  {| indicator_get_thread := vc_get env;
     indicator_current := ck_occurred checker;
     indicator_type := vc_type env |}.

Section Client.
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
  Variable finalize : Id -> option E -> heap -> heap -> Prop.

  Local Notation state := (thread_rest γ ptr instance tls t rest).
  Local Notation runtime := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation class := (exception_address ptr instance).
  Local Notation owned := (counted_owned γ ptr).

  (* The client drops the optional result before probing the thread's
     exception indicator. The same pointer and count heap is used by
     the dispatcher, the callback, decref and the indicator read. *)
  Theorem wp_counted_invoke_error client api occurred drop xdec dec dealloc check p f w :
    noargs_agreement m ->
    fntbl_entry client (impl_client_invoke_error occurred api drop) -∗
    fntbl_entry api (noargs_body env) -∗
    fntbl_entry occurred (impl_PyErr_Occurred (ck_occurred checker) (vc_get env)) -∗
    fntbl_entry drop (ReleaseCode.impl_Py_DecRef xdec) -∗ fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) -∗
    fntbl_entry dec (ReleaseCode.impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    vector_code tls env checker -∗ vector_table_access ptr rest m resolve -∗
    vector_callbacks m runtime owned owned ptr resolve -∗
    vector_fallback m runtime owned owned ptr env t resolve -∗
    owned p f -∗ runtime w None -∗
    WP call_ptr client p {{ v, owned p f ∗ ∃ item err mid after,
      ⌜callback_effect (calls m) f w item err mid⌝ ∗
      ⌜drop_effect (released outside finalize) item err mid after⌝ ∗
      ⌜indicator_value class after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros (Hagree) "Hclient Hfn Hoccurred Hdrop Hxdec Hdec Htest Hfree
      #Hcode Hfields Hcallbacks Hfallback Hp Hw".
    iPoseProof (wp_counted_release γ ptr outside state finalize _ _ _ _ _
      with "Hdrop Hxdec Hdec Htest Hfree") as "Hdec".
    iDestruct (wp_counted_indicator γ ptr outside instance tls t rest
      (vector_indicator env checker) occurred with "[Hoccurred]") as "[_ Hread]".
    { iDestruct "Hcode" as "(Hget & _ & (_ & _ & Htype & _) & _ & _ & Hcurrent)".
      by iFrame "Hget Htype Hcurrent Hoccurred". }
    iPoseProof (counted_vector_implementation γ ptr outside instance tls t rest m resolve env checker
      with "Hcode Hfields Hcallbacks Hfallback") as "Hlib".
    iDestruct (wp_vector_implementation with "Hlib") as "[Hget Hdispatch]".
    iPoseProof (wp_PyObject_CallNoArgs _ _ _ _ _ _ _ api Hagree
      with "Hfn Hget Hdispatch") as "Hcall".
    by iApply (wp_invoke_error with "Hclient Hcall Hdec Hread Hp Hw").
  Qed.
End Client.
