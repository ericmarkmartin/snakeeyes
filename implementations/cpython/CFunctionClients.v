From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects MethodDef CFunctions.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import SizeDispatch ReferenceCode ReferenceCounts Retain
  CFunctionCode CFunctionCheck CFunctionFields CFunctionView CFunction.
From SnakeEyes.Examples.CFunctions Require Import Code Proof.

Section Getters.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable pointer_of : W -> O -> loc.
  Local Notation deps := (getter_dependencies m runtime receiver N address code live pointer_of).

  Lemma wp_flags_client client env api helper :
    fntbl_entry client (impl_client_flags api) -∗
    fntbl_entry api (getter_body GetFlags env helper) -∗ deps GetFlags env helper -∗
    flags_api m runtime receiver client.
  Proof.
    iIntros "Hclient Hapi Hdeps". iApply (wp_flags with "Hclient").
    by iApply (wp_PyCFunction_GetFlags with "Hapi Hdeps").
  Qed.

  Lemma wp_code_client client env api helper :
    fntbl_entry client (impl_client_code api) -∗
    fntbl_entry api (getter_body GetCode env helper) -∗ deps GetCode env helper -∗
    code_api m runtime receiver address client.
  Proof.
    iIntros "Hclient Hapi Hdeps". iApply (wp_code with "Hclient").
    by iApply (wp_PyCFunction_GetFunction with "Hapi Hdeps").
  Qed.

  Lemma wp_self_client client env api helper :
    fntbl_entry client (impl_client_self api) -∗
    fntbl_entry api (getter_body GetSelf env helper) -∗ deps GetSelf env helper -∗
    self_api m runtime receiver live pointer_of client.
  Proof.
    iIntros "Hclient Hapi Hdeps". iApply (wp_self with "Hclient").
    by iApply (wp_PyCFunction_GetSelf with "Hapi Hdeps").
  Qed.
End Getters.

Record function_link := FunctionLink {
  function_env : getter_env;
  code_api_addr : loc;
  code_helper : loc;
  self_api_addr : loc;
  self_helper : loc;
}.

Definition direct_code `{!refinedcG Σ} f client : iProp Σ :=
  (fntbl_entry client (impl_client_direct (code_api_addr f) (self_api_addr f)) ∗
   check_code (function_env f) ∗
   fntbl_entry (code_api_addr f) (getter_body GetCode (function_env f) (code_helper f)) ∗
   fntbl_entry (code_helper f) impl_PyCFunction_GET_FUNCTION ∗
   fntbl_entry (self_api_addr f) (getter_body GetSelf (function_env f) (self_helper f)) ∗
   fntbl_entry (self_helper f) impl_PyCFunction_GET_SELF)%I.

Section Direct.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable pointer_of : W -> O -> loc.
  Local Notation ref := (reference receiver).
  Local Notation view := (inspected N address code live pointer_of).

  (* Both getters preserve the same function fields. The callback has
     its own effect and must accept precisely the retrieved self. *)
  Theorem wp_known_direct f client h p x w b invoke :
    convention_of (flags b) = Some OneArg ->
    direct_code f client -∗ view (function_env f) h w (Some b) -∗
    callback_api runtime receiver owned live pointer_of invoke (address (callback_code b)) -∗
    ref p x -∗ runtime w None -∗
    WP call_pair client h p {{ v, view (function_env f) h w (Some b) ∗ ref p x ∗
      object_post runtime owned (invoke (exposed_self b) x w) v }}.
  Proof.
    iIntros (Hkind) "(Hclient & #Hcheck & Hcode & Hget & Hself & Hread) Hview Hcb Hx Hw".
    iApply (wp_direct_known runtime receiver owned address live pointer_of
      client (code_api_addr f) (self_api_addr f) h p x w b invoke
      (view (function_env f) h w (Some b)) Hkind with "Hclient [Hcode Hget Hself Hread Hview Hw] Hcb Hx").
    iPoseProof (wp_known_builtin with "Hcode Hcheck Hget Hview") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hview]".
    iSplit; first by iPureIntro; apply Hv.
    iPoseProof (wp_known_builtin with "Hself Hcheck Hread Hview") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (z) "[%Hz Hview]". by iFrame.
  Qed.
End Direct.

Section CountedEcho.
  Context {Fn E : Type} `{Countable Id, !objectsG Σ Id, !refinedcG Σ}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.

  Definition echo_code d := fntbl_entry (address (method_code d)) (impl_client_echo retain).

  Local Notation runtime := (counted_runtime γ ptr outside rest).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation ref := (reference receiver).
  Local Notation resolve := (λ _ : object_heap Id, ptr).
  Local Notation view := (inspected N address echo_code live resolve).

  (* The registered code supplies the generated echo callback itself.
     Its result is a new counted root for exactly the argument object. *)
  Theorem wp_registered_echo f client xinc inc h p x w b :
    convention_of (flags b) = Some OneArg ->
    direct_code f client -∗
    fntbl_entry retain (ReferenceCode.impl_Py_IncRef xinc) -∗
    fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) -∗
    fntbl_entry inc ReferenceCode.impl_Py_INCREF -∗
    view (function_env f) h w (Some b) -∗ ref p x -∗ runtime w None -∗
    WP call_pair client h p {{ v, ⌜v = val_of_loc (ptr x)⌝ ∗
      view (function_env f) h w (Some b) ∗ ref p x ∗ root γ x ∗ runtime w None }}.
  Proof.
    iIntros (Hkind) "Hcode Hretain Hxinc Hinc Hview Hx Hw".
    iAssert (echo_code (definition b)) as "#Hecho".
    { iDestruct "Hview" as "[_ Hfields]".
      iDestruct "Hfields" as (ml) "(_ & [_ #Hecho] & _)". done. }
    iPoseProof (wp_Py_IncRef runtime receiver owned with "Hretain Hxinc Hinc []")
      as "Hinc"; first iApply counted_arguments.
    iPoseProof (wp_echo runtime receiver owned live resolve with "Hecho Hinc") as "Hcb".
    iPoseProof (wp_known_direct runtime receiver owned N address echo_code live resolve
      f client h p x w b (λ _ y, succeed y) Hkind with "Hcode Hview Hcb Hx Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & Hpost)".
    iDestruct "Hpost" as (out after [-> ->]) "[Howned $]".
    iDestruct "Howned" as (q [Hv Hnz]) "[-> $]".
    iPureIntro. destruct (val_of_to_loc _ _ Hv) as [Heq|[_ Heq]]; first done.
    by rewrite Heq in Hnz.
  Qed.

  (* One way to establish the view from physical cells. Publishing
     the method makes the field invariant reusable on subsequent calls. *)
  Corollary wp_exact_echo f client xinc inc h ml q p x w (b : builtin Id Fn) :
    convention_of (flags b) = Some OneArg ->
    (∀ s, exposed_self b = Some s -> live w s ∧ (ptr s).2 ≠ 0) ->
    direct_code f client -∗
    fntbl_entry (address (callback_code b)) (impl_client_echo retain) -∗
    fntbl_entry retain (ReferenceCode.impl_Py_IncRef xinc) -∗
    fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) -∗
    fntbl_entry inc ReferenceCode.impl_Py_INCREF -∗
    object_type h (getter_base (function_env f)) -∗
    loc_in_bounds (getter_base (function_env f)) 0 -∗
    alloc_alive_loc (getter_base (function_env f)) -∗
    method_pointer h ml -∗ method_fields address ml (definition b) q -∗
    visible_self h (definition b) (stored_location resolve w b) -∗
    ref p x -∗ runtime w None -∗
    WP call_pair client h p {{ v, ⌜v = val_of_loc (ptr x)⌝ ∗
      view (function_env f) h w (Some b) ∗ ref p x ∗ root γ x ∗ runtime w None }}.
  Proof.
    iIntros (Hkind Hlive) "Hcode #Hecho Hretain Hxinc Hinc Hobj Hb Halive Hml Hfields Hself Hx Hw".
    iMod (publish_method N address echo_code ml (definition b) q with "Hfields []")
      as "#Hentry"; first by iModIntro.
    iApply (wp_registered_echo _ _ _ _ _ _ _ _ _ Hkind
      with "Hcode Hretain Hxinc Hinc [Hobj Hb Halive Hml Hself] Hx Hw").
    iSplitL "Hobj Hb Halive"; first by iApply (exact_getter_type with "Hobj Hb Halive").
    iExists ml. by iFrame "Hentry ∗".
  Qed.
End CountedEcho.
