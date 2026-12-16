From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Stack Reference VectorCount.
From SnakeEyes.CPython Require Import ReferenceCounts Thread ThreadCounts CheckCallFrame
  VectorFields VectorDispatchFrame VectorDispatch VectorBridge VectorExport VectorCounts VectorMethodCounts
  VectorOneFrame VectorOneDispatch VectorOneArg ByteArrayConcatCode.

Require SnakeEyes.Examples.Representation.Code.

Local Open Scope string_scope.

(* The interpreter resolves PyByteArray_Type's constructor at call time.
   This proof preserves the entire result and all callback effects. *)
Section FromObject.
  Context `{!refinedcG Σ}.

  Lemma wp_PyByteArray_FromObject api t one p (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PyByteArray_FromObject t one) -∗
    WP call_pair one t p {{ Φ }} -∗ WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall". iApply (wp_unary with "Hfn").
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /AddrOf /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_cast_loc _ _ _ _ (val_to_of_loc t)). iNext.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hpost".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.
End FromObject.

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
  Local Notation runtime := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation owned := (counted_owned γ ptr).

  Theorem wp_counted_from_object client api one p f x w :
    (forall h z, live h z -> live (heap_of m h) z) ->
    fntbl_entry client (Code.impl_client_bytearray_from api) -∗
    fntbl_entry api (impl_PyByteArray_FromObject p one) -∗
    fntbl_entry one (onearg_body env) -∗ vector_code tls env checker -∗
    vector_table_access ptr rest m resolve -∗ onearg_callbacks m runtime owned owned ptr resolve -∗
    vector_fallback m runtime owned owned ptr env t resolve -∗
    owned p f -∗ owned (ptr x) x -∗ runtime w None -∗
    WP call_ptr client (ptr x) {{ v, owned p f ∗ owned (ptr x) x ∗
      object_post runtime owned (direct m f (VectorArgs [x] []) w) v }}.
  Proof.
    iIntros (Hgraph) "Hclient Hfn Hcall Hcode Hfields Hcallbacks Hfallback Hp Hx Hw".
    iApply (wp_forward_ptr with "Hclient").
    iApply (wp_PyByteArray_FromObject with "Hfn").
    by iApply (wp_counted_onearg γ ptr outside instance tls t rest m resolve env checker
      one p f x w Hgraph with "Hcall Hcode Hfields Hcallbacks Hfallback Hp Hx Hw").
  Qed.
End Counted.
