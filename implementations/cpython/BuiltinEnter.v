From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodDef.
From SnakeEyes.CAPI Require Import Binary Stack Branch MethodDef.
From SnakeEyes.CPython Require Import Fields BufferRequest RecursiveCall CFunctionCode
  CFunctionFields VectorExport BuiltinVectorFrame.

Local Open Scope string_scope.

Section Enter.
  Context `{!refinedcG Σ} {W E Fn : Type}.
  Variable check : effect W unit E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable entered : iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable env : builtin_vector_symbols.
  Variable t : loc.

  Definition bv_recursion :=
    recursion_enter check runtime nested entered (bv_guard env) t (bv_context env)
      (abstract_bytes " while calling a Python object").

  Definition bv_entry_result d w v : iProp Σ :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ ∃ e after, ⌜check w (Raised e) after⌝ ∗ runtime after (Some e)) ∨
     (⌜v = val_of_loc (address (method_code d))⌝ ∗
       ∃ mid, ⌜check w (Returned tt) mid⌝ ∗ entered ∗ nested mid None))%I.

  (* The guard executes before ml_meth is read. Failure returns NULL
     without producing a token or requiring a matching leave. *)
  Theorem wp_cfunction_enter_call p ml d w :
    fntbl_entry (bv_enter env) (bv_enter_body env) -∗
    fntbl_entry (bv_get_code env) impl_PyCFunction_GET_FUNCTION -∗
    bv_recursion -∗ method_pointer p ml -∗ method_entry N address code ml d -∗ runtime w None -∗
    WP call_pair (bv_enter env) t p {{ v, method_pointer p ml ∗ bv_entry_result d w v }}.
  Proof.
    iIntros "Hfn Hget #Hguard Hml #Hentry Hw".
    iApply (wp_call (val_of_loc (bv_enter env)) [val_of_loc t; val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hl) "Hargs Hlocals".
      inversion Hl as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst. inversion Hbx; subst.
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ method_pointer p ml ∗
                       bv_entry_result d w v)%I). iSplitL.
      + va_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value.
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct ("Hguard" with "Hw") as (frac) "[Hmsg Hcall]".
        iApply (wp_wand with "(Hcall Hmsg)"). iIntros (v) "Hdepth".
        iDestruct "Hdepth" as (n Hv) "Hdepth". iApply (wps_if _ _ _ _ _ _ _ _ Hv).
        destruct (bool_decide (n ≠ 0)).
        * va_jump. iApply wps_return.
          iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". iFrame "Ha Hb Hml".
          iLeft. by iFrame.
        * va_jump. va_jump. wps_bind. iApply wp_operand.
          iApply wp_call_bind. iApply @wp_value. simpl.
          iPoseProof (read_local _ p Hb) as "#Hread".
          iPoseProof (read_cast with "Hread") as "#Hcast".
          iApply ("Hcast" with "Hb"). iIntros "Hb".
          iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
          iPoseProof (wp_PyCFunction_GET_FUNCTION with "Hget Hml Hentry") as "Hcall".
          iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hml]". destruct Hr as [-> _].
          iApply wp_cast_loc; first apply val_to_of_loc. iNext. iApply wps_return.
          iFrame "Ha Hb Hml". iRight. by iFrame.
      + iIntros (v) "(Ha & Hb & Hml & Hout)". simpl. by iFrame.
  Qed.
End Enter.
