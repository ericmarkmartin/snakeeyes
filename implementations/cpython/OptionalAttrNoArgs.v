From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Thread VectorCallCode VectorFields
  VectorDispatchFrame VectorDispatch VectorExport.

Local Open Scope string_scope.

(* A one-shot version of the no-argument call, for an effectful lookup
   slot. The caller provides one invocation, with its exact postcondition. *)
Section Call.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable env : vector_symbols.
  Variable t : loc.

  Definition noargs_entry api :=
    fntbl_entry api (impl_PyObject_CallNoArgs (vc_dispatch env) (vc_get env)).

  Lemma wp_noargs_invoke api p w (Φ : val -> iProp Σ) :
    noargs_entry api -∗ thread_get runtime (vc_get env) t -∗ runtime w None -∗
    (runtime w None -∗
      WP vector_invoke (vc_dispatch env) t p NULL_loc (i2v 0 u64) NULL_loc {{ Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hapi Hget Hw Hcall".
    iApply (wp_one_local "func" "tstate" with "Hapi"); [done|done|done|].
    iIntros (a b Ha) "Ha Hb". va_jump.
    iApply (wps_get_thread with "Hget Hw Hb"). iIntros (Hb) "Hb Hw".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value.
    iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext. iApply @wp_value.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "(Hcall Hw)"). iIntros (v) "Hpost".
    iApply wps_return. by iFrame.
  Qed.

  Context {O : Type}.
  Variable owned : loc -> O -> iProp Σ.

  (* A Python str subclass with __call__ need not support vectorcall.
     CPython obtains a signed count of zero and takes the tp_call bridge.
     The callback sees its header permissions again before reentry. *)
  Lemma wp_noargs_fallback api p w info (Φ : val -> iProp Σ) :
    noargs_entry api -∗ thread_get runtime (vc_get env) t -∗
    vd_entries runtime owned env t -∗ vector_fields p None info -∗ runtime w None -∗
    (vector_fields p None info -∗ runtime w None -∗
      ∀ n, ⌜val_to_Z n i64 = Some 0⌝ -∗
        WP vector_invoke (vc_fallback env) t p NULL_loc n NULL_loc {{ Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hthread Hentries Hinfo Hw Hcall".
    iApply (wp_noargs_invoke with "Hfn Hthread Hw"). iIntros "Hw".
    iApply (wp__PyObject_VectorcallTstate runtime owned env t p NULL_loc (i2v 0 u64) 0 NULL_loc Φ ltac:(done)
      with "Hentries"). iExists None,info. iFrame "Hinfo".
    iIntros "Hinfo". by iApply ("Hcall" with "Hinfo Hw").
  Qed.
End Call.
