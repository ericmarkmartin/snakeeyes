From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Effects Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceCounts Thread Indicator RecursiveCall
  CFunctionCode CFunctionHeap CFunctionInstall VectorFields VectorDispatch VectorExport VectorOneFrame
  VectorMethodCounts CheckCallFrame BuiltinVectorFrame BuiltinEnter BuiltinGuard
  BuiltinVector BuiltinVectorHeap BuiltinEcho.

From SnakeEyes.Examples.VectorCall Require Import Code.

Section Entries.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable rest inner : option E -> iProp Σ.
  Variable ordinary method : Id.
  Variable retain : loc.
  Variable check : effect W unit E.
  Variable entered : iProp Σ.
  Variable vector : vector_symbols.
  Variable builtin_env : builtin_vector_symbols.
  Variable tls t : loc.
  Variable checker : check_symbols.
  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation nested := (function_runtime γ η ptr outside inner class_of).
  Local Notation edge := (counted_owned γ ptr).

  Definition echo_handler_code slot : iProp Σ :=
    (fntbl_entry (fn_loc slot) (bv_body builtin_env true) ∗
      fntbl_entry (bv_keywords builtin_env) (bv_keywords_body builtin_env) ∗
      fntbl_entry (bv_enter builtin_env) (bv_enter_body builtin_env) ∗
      fntbl_entry (bv_get_code builtin_env) impl_PyCFunction_GET_FUNCTION ∗
      fntbl_entry (bv_get_self builtin_env) impl_PyCFunction_GET_SELF ∗
      ∃ xinc inc, fntbl_entry retain (ReferenceCode.impl_Py_IncRef xinc) ∗
        fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) ∗
        fntbl_entry inc ReferenceCode.impl_Py_INCREF)%I.

  Definition echo_dispatch_code slot : iProp Σ :=
    (vector_code tls vector checker ∗ echo_handler_code slot)%I.

  Definition echo_vector_code api slot : iProp Σ :=
    (fntbl_entry api (onearg_body vector) ∗ echo_dispatch_code slot)%I.

  Definition echo_client_code client api slot : iProp Σ :=
    (fntbl_entry client (impl_client_one api) ∗ fntbl_entry api (vector_body vector) ∗
      echo_dispatch_code slot)%I.

  Lemma link_echo_dispatch slot class :
    bv_thread builtin_env = vc_get vector -> bv_nargs builtin_env = vc_count vector ->
    echo_dispatch_code slot -∗ thread_access runtime tls t -∗ indicator_access runtime class t -∗
    bv_recursion check runtime nested entered builtin_env t -∗
    recursion_leave runtime nested entered (bv_leave builtin_env) t -∗
    thread_get runtime (vc_get vector) t ∗
    echo_dispatch γ η ptr outside rest inner ordinary method retain check entered
      vector builtin_env t slot.
  Proof.
    iIntros (Hget Hcount)
      "((Hget & Hdispatch & Hinline & #Hcount & Hcheck & Hoccurred) & Hslot & Hkw &
        Henter & Hcode & Hself & Hinc) Htls Hindicator Hguard Hleave".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iDestruct "Hinline" as "(Hinline & Hfeature & #Htype & Hcopy)".
    iPoseProof (link_vector_dispatch runtime edge vector t class checker (vc_type vector)
      with "Hdispatch [$Hinline $Hfeature $Htype $Hcopy] Hcount Hcheck [Hoccurred Hindicator] []")
      as "Hdispatch".
    { by iFrame "Hoccurred Htype Hindicator". }
    { iApply function_result_live. }
    rewrite /echo_dispatch /bv_entries /bv_guard_entries Hget Hcount.
    by iFrame "Hdispatch Hthread Hcount ∗".
  Qed.

  Lemma link_echo_vector api slot class :
    bv_thread builtin_env = vc_get vector -> bv_nargs builtin_env = vc_count vector ->
    echo_vector_code api slot -∗ thread_access runtime tls t -∗ indicator_access runtime class t -∗
    bv_recursion check runtime nested entered builtin_env t -∗
    recursion_leave runtime nested entered (bv_leave builtin_env) t -∗
    echo_vector_entries γ η ptr outside rest inner ordinary method retain check entered
      vector builtin_env t api slot.
  Proof.
    iIntros (Hget Hcount) "[$ Hcode] Htls Hindicator Hguard Hleave".
    by iApply (link_echo_dispatch slot class Hget Hcount with
      "Hcode Htls Hindicator Hguard Hleave").
  Qed.

  Lemma link_echo_client client api slot class :
    bv_thread builtin_env = vc_get vector -> bv_nargs builtin_env = vc_count vector ->
    echo_client_code client api slot -∗ thread_access runtime tls t -∗ indicator_access runtime class t -∗
    bv_recursion check runtime nested entered builtin_env t -∗
    recursion_leave runtime nested entered (bv_leave builtin_env) t -∗
    echo_client_entries γ η ptr outside rest inner ordinary method retain check entered
      vector builtin_env t client api slot.
  Proof.
    iIntros (Hget Hcount) "($ & $ & Hcode) Htls Hindicator Hguard Hleave".
    by iApply (link_echo_dispatch slot class Hget Hcount with
      "Hcode Htls Hindicator Hguard Hleave").
  Qed.
End Entries.

Section Thread.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable class_of : builtin Id Fn -> Id.
  Variable class : E -> loc.
  Variable tls t : loc.
  Variable extra : option E -> iProp Σ.

  Definition function_thread err : iProp Σ :=
    (thread_cell tls t ∗ (∃ p, indicator_view (λ _ : unit, class) t tt err p) ∗ extra err)%I.

  Local Notation runtime := (function_runtime γ η ptr outside function_thread class_of).

  Lemma function_thread_access :
    ⊢ thread_access runtime tls t ∗ indicator_access runtime (λ _ : W, class) t.
  Proof.
    iSplit; iIntros "!>" (w err) "Hw".
    - iDestruct "Hw" as (roots) "(Htable & Hcounts & Htls & Hrest)".
      iFrame "Htls". iIntros "Htls". iExists roots. by iFrame.
    - iDestruct "Hw" as (roots) "(Htable & Hcounts & Htls & Hview & Hextra)".
      iDestruct "Hview" as (p) "Hview". iExists p. iSplitL "Hview"; first done.
      iIntros "Hview". iExists roots. by iFrame.
  Qed.
End Thread.
