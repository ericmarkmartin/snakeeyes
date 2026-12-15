From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodDef.
From SnakeEyes.CAPI Require Import Binary Stack MethodDef Reference VectorCount.
From SnakeEyes.CPython Require Import Thread RecursiveCall CFunctionCode CFunctionFields
  VectorCountCode VectorDispatchFrame BuiltinVectorFrame BuiltinArity BuiltinGuard BuiltinInvoke.

Section Builtin.
  Context `{!refinedcG Σ} {W E O Fn : Type}.
  Variable check : effect W unit E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable entered : iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable env : builtin_vector_symbols.
  Variable t : loc.

  Definition bv_entries : iProp Σ :=
    (thread_get runtime (bv_thread env) t ∗
      fntbl_entry (bv_keywords env) (bv_keywords_body env) ∗
      fntbl_entry (bv_nargs env) impl__PyVectorcall_NARGS ∗
      bv_guard_entries check runtime nested entered env t ∗
      fntbl_entry (bv_get_self env) impl_PyCFunction_GET_SELF ∗
      recursion_leave runtime nested entered (bv_leave env) t)%I.

  (* Both METH_O and METH_NOARGS. A matched positional call uses
     args[0] or NULL respectively. Neither path needs access to a
     scratch word. Recursion failure and a raising C callback are
     distinct outcomes of the chain. *)
  Theorem wp_cfunction_vectorcall one api p args v raw share x ml d self fn w
      (R : iProp Σ) (action : effect W O E) :
    val_to_Z v u64 = Some raw -> nargs raw = bool_to_Z one ->
    address (method_code d) = fn_loc fn ->
    fntbl_entry api (bv_body env one) -∗ bv_entries -∗
    method_pointer p ml -∗ method_entry N address code ml d -∗ visible_self p d self -∗
    bv_array one args share x -∗ runtime w None -∗ R -∗
    (∀ mid, ⌜check w (Returned tt) mid⌝ -∗ R -∗ nested mid None -∗
       WP call_pair (fn_loc fn) (bv_self d self) (bv_actual one x)
         {{ r, R ∗ object_post nested owned (action mid) r }}) -∗
    WP vector_public api p args v NULL_loc {{ r,
      method_pointer p ml ∗ visible_self p d self ∗ bv_array one args share x ∗ R ∗
      object_post runtime owned (Effects.chain check (λ _, action) w) r }}.
  Proof.
    iIntros (Hv Hmatch Haddr) "Hapi (Hthread & Hkeywords & Hcount & Hguard & Hself & Hleave)
      Hml #Hentry Hfield Harray Hw HR Hcb".
    iApply (wp_bv_frame _ _ _ _ _ _ _ _ _ Hv with "Hapi").
    iIntros (f Hl) "Hargs (Hr & Hn & Hs & Hm & Ht & _)".
    iApply (wps_bv_thread _ _ _ _ _ _ _ _ _ _ Hl with "Hthread Hkeywords Hargs Ht Hw").
    iIntros "(Hp & Ha & Hv & Hk) Ht Hw".
    iApply (wps_bv_arity _ _ _ _ _ _ Hl Hv with "Hcount Hv Hn").
    iIntros (n Hn) "Hv Hn".
    rewrite (bool_decide_false (nargs raw ≠ bool_to_Z one)); last by intros Hne; apply Hne.
    have [Hbase [_ [Hsize _]]] := Hl.
    iPoseProof (forget_int _ _ _ _ Hsize Hn with "Hn") as "Hn".
    iApply (wps_bv_guard check runtime nested entered N address code env t one f p ml d fn w _
      Hl Haddr with "Hguard Hml Hentry Hw Hp Ht Hm"). iSplit.
    - iIntros (e after Hfail) "Hml Hw Hp Ht Hm".
      iPoseProof (va_forget _ p args _ _ NULL_loc Hbase Hv with "[$Hp $Ha $Hv $Hk]") as "Hargs".
      iFrame "Hargs Hr Hn Hs Hm Ht Hml Hfield Harray HR".
      iExists (Raised e), after. iSplit; first by iPureIntro; apply chain_raised; left.
      iFrame. iPureIntro. apply val_to_of_loc.
    - iIntros (mid Hcheck) "Hml Htoken Hnested Hp Ht Hm".
      iPoseProof ("Hcb" $! mid with "[] HR Hnested") as "Hinvoke"; first done.
      iApply (wps_bv_invoke runtime nested owned entered N address code env t
        one f p args share x ml d self fn action mid R _ Hl
        with "Hself Hleave Htoken Hml Hentry Hfield Harray Hp Ha Hm Hr Ht Hinvoke").
      iIntros (r) "Hml Hfield Harray Hp Ha Hm Hr Ht HR Hout".
      iPoseProof (va_forget _ p args _ _ NULL_loc Hbase Hv with "[$Hp $Ha $Hv $Hk]") as "Hargs".
      iFrame "Hargs Hr Hn Hs Hm Ht Hml Hfield Harray HR".
      iDestruct "Hout" as (out after Hrun) "Hnew". iExists out, after. iFrame.
      iPureIntro. by exists (Returned tt), mid.
  Qed.
End Builtin.
