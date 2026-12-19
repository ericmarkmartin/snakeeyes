From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Ternary.
From SnakeEyes.CPython Require Import Thread ExceptionCode MemCopyModel VectorFields
  VectorCopyModel VectorBridge BoundArguments BoundVector BoundCallbacks
  PackedCallFrame PackedCall PackedCallLoan.

Section Services.
  Context `{!refinedcG Σ} {W E : Type}.

  Lemma link_packed (runtime : W -> option E -> iProp Σ) env e api tls t :
    fntbl_entry api (pk_body env e) -∗
    fntbl_entry (vc_get env) (impl__PyThreadState_GET tls) -∗
    fntbl_entry (vc_type env) VectorCallCode.impl_Py_TYPE -∗
    fntbl_entry (vc_copy env) memcpy_body -∗ thread_access runtime tls t -∗
    pk_entries env e api ∗ thread_get runtime (vc_get env) t.
  Proof.
    iIntros "Hapi Hget Htype Hcopy Htls".
    iPoseProof (wp_copy_word_model with "Hcopy") as "Hcopy".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "Hget". by iFrame.
  Qed.
End Services.

Section Callbacks.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable resolve : W -> Id -> option addr.

  Theorem wp_PyVectorcall_Call_vector env e mt dict api size t p a f args w :
    dispatch (calls m) w f = VectorCall ->
    pk_entries env e api -∗ bc_vector_entries mt dict (pk_invoke e) size -∗
    thread_get runtime (vc_get env) t -∗ vector_target_access m runtime receiver resolve -∗
    vector_callbacks m runtime receiver owned address resolve -∗
    bc_unpack m runtime receiver address a f args w -∗
    receiver p f -∗ receiver a args -∗ runtime w None -∗
    WP call_three api p (val_of_loc a) NULL_loc {{ bc_result m runtime receiver owned p a f args w }}.
  Proof.
    iIntros (Hroute) "Hapi Hcode Hget #Htarget #Hcallbacks Hopen Hp Ha Hw".
    iApply (wp_pk_selected with "Hapi Hget Hw").
    iIntros "Hw". iDestruct ("Htarget" with "Hp Hw") as "[%Hresolve Hfields]".
    destruct (proj2 Hresolve Hroute) as [fn Hfn].
    iEval (rewrite Hfn) in "Hfields".
    iDestruct "Hfields" as (info) "[Hfields Hclose]".
    iExists fn, info. iFrame "Hfields". iIntros "Hfields".
    iDestruct ("Hclose" with "Hfields") as "[Hp Hw]".
    iDestruct (bc_selected m runtime receiver owned address resolve p a f args fn w Hroute Hfn
      with "Hcallbacks Hopen Hp Ha Hw") as (q xs) "[Htuple Hdirect]".
    by iApply (wp__PyVectorcall_Call with "Hcode Htuple Hdirect").
  Qed.
End Callbacks.
