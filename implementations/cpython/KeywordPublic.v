From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls VectorCall.
From SnakeEyes.CAPI Require Import Reference Calls VectorCall.
From SnakeEyes.CPython Require Import Thread TruthCode VectorBridge VectorDictFrame
  MakeTpCallFrame MakeTpCallNoArgs BoundCallCode BoundCall BoundPublic BoundSlot
  PackedCallFrame PackedCall KeywordArguments KeywordBinding KeywordSlot.

Section API.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable resolve : W -> Id -> option addr.
  Local Notation target := (vector_target_access m runtime receiver resolve).
  Local Notation services := (kw_services m runtime receiver owned address resolve).

  Theorem wp_PyVectorcall_Call_packed env e mt dict api size t :
    pk_entries env e api -∗ thread_get runtime (VectorFields.vc_get env) t -∗ target -∗
    services mt dict (pk_invoke e) size t -∗ packed_api m runtime receiver owned api.
  Proof.
    iIntros "Hapi Hget Htarget Hservices".
    iPoseProof (kw_vector_entry with "Hapi Hget") as "Hentry".
    by iApply (implement_packed_api with "Hentry Htarget Hservices").
  Qed.

  (* A caller with vector evidence can use the same specification at
     both public entries without proving the fallback protocol. *)
  Theorem wp_PyObject_Call_packed env mt dict api internal vector get size t :
    fntbl_entry api (impl_PyObject_Call internal get) -∗ bc_entries mt dict vector env internal -∗
    thread_get runtime get t -∗ target -∗ services mt dict vector size t -∗
    packed_api m runtime receiver owned api.
  Proof.
    iIntros "Hapi Hcode Hget Htarget Hservices".
    iPoseProof (kw_object_entry with "Hapi Hcode Hget") as "Hentry".
    by iApply (implement_packed_api with "Hentry Htarget Hservices").
  Qed.

  (* The ordinary entry accepts any callable, including objects without
     vectorcall and objects whose type advertises it but whose own
     vector function is NULL. It can also diagnose a missing tp_call. *)
  Theorem wp_PyObject_Call_kwargs env mt dict api internal vector get size t check nested entered :
    fntbl_entry api (impl_PyObject_Call internal get) -∗
    bc_entries mt dict vector env internal -∗ fntbl_entry (mt_type mt) impl_Py_TYPE -∗
    thread_get runtime get t -∗ target -∗ services mt dict vector size t -∗
    mt_checks check runtime nested owned entered mt t -∗
    kw_slots m runtime nested receiver owned check mt t -∗
    kwargs_spec (calls m) runtime receiver owned api.
  Proof.
    iIntros "#Hapi #Hcode #Htype #Hget #Htarget (#Hbody & #Hdict & #Hcheck & #Hcallbacks & #Hsource)
      #Hdepth #Hslots !>".
    iIntros (p a k f args keywords w Htuple Hvalid) "Hp Ha Hk Hw".
    iApply (wp_PyObject_Call with "Hapi Hget Hw").
    iIntros "Hw". iApply (wp__PyObject_Call with "Hcode").
    iDestruct ("Htarget" with "Hp Hw") as "[%Hresolve Hfields]".
    iDestruct "Hfields" as (info) "[Hfields Hclose]".
    iExists (resolve w f), info. iFrame "Hfields". iIntros "Hfields".
    iDestruct ("Hclose" with "Hfields") as "[Hp Hw]".
    destruct (resolve w f) as [fn|] eqn:Hfn.
    - have Hroute : dispatch (calls m) w f = VectorCall by apply Hresolve; eexists.
      iPoseProof ("Hsource" $! fn p a k f args keywords w with "[//] [//] [//]") as "Hinputs".
      by iApply (wp_vector_packed m runtime receiver owned address resolve dict t mt vector
        size fn p a k f args keywords w Hroute Hfn with
        "Hbody Hdict Hcheck Hcallbacks Hinputs Hp Ha Hk Hw").
    - have Hother : dispatch (calls m) w f ≠ VectorCall by rewrite -Hresolve.
      iApply (bc_read_slot with "Htype").
      by iApply (kw_fallback m runtime nested receiver owned check entered mt t
        p a k f args keywords w Hother Htuple Hvalid with "Hdepth Hslots Hp Ha Hk Hw").
  Qed.
End API.
