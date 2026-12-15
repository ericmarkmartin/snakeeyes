From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import CString.
From SnakeEyes.CPython Require Import BufferRequest Thread Indicator CFunctionHeap CFunctionInstall
  VectorFields CheckCallFrame BuiltinVectorFrame BuiltinEnter BuiltinEcho BuiltinEchoEntries
  RecursiveCall RecursionCode RecursionBudget RecursionOverflow RecursionEnter RecursionState
  RecursionBridge VectorCopyModel VectorExport VectorOneFrame.
From SnakeEyes.Examples.VectorCall Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition echo_context := abstract_bytes " while calling a Python object".

Section Budget.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable ordinary method : Id.
  Variable class : E -> loc.
  Variable tls t : loc.
  Variable extra : option E -> iProp Σ.
  Variable env : builtin_vector_symbols.
  Variable q : Qp.
  Variable n : Z.

  Definition echo_token := cstring_fraction (bv_context env) q echo_context.
  Definition echo_outer := function_thread class tls t
    (λ err, (recursion_cells t n 0 ∗ echo_token ∗ extra err)%I).
  Definition echo_inner := function_thread class tls t
    (λ err, (recursion_cells t (n - 1) 0 ∗ extra err)%I).

  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation runtime := (function_runtime γ η ptr outside echo_outer class_of).
  Local Notation nested := (function_runtime γ η ptr outside echo_inner class_of).
  Local Notation bare := (function_runtime γ η ptr outside (function_thread class tls t extra) class_of).

  Lemma function_outer w err :
    runtime w err ⊣⊢ recursion_cells t n 0 ∗ echo_token ∗ bare w err.
  Proof.
    iSplit.
    - iDestruct 1 as (roots) "(Htable & Hcounts & Htls & Hview & $ & $ & Hextra)".
      iExists roots. by iFrame.
    - iIntros "(Hcells & Htoken & Hw)".
      iDestruct "Hw" as (roots) "(Htable & Hcounts & Htls & Hview & Hextra)".
      iExists roots. by iFrame.
  Qed.

  Lemma function_inner w err :
    nested w err ⊣⊢ recursion_cells t (n - 1) 0 ∗ bare w err.
  Proof.
    iSplit.
    - iDestruct 1 as (roots) "(Htable & Hcounts & Htls & Hview & $ & Hextra)".
      iExists roots. by iFrame.
    - iIntros "[Hcells Hw]".
      iDestruct "Hw" as (roots) "(Htable & Hcounts & Htls & Hview & Hextra)".
      iExists roots. by iFrame.
  Qed.

  Variable e : recursion_symbols.
  Variable retain : loc.
  Variable vector : vector_symbols.
  Variable checker : check_symbols.

  Definition echo_symbols_agree :=
    bv_thread env = vc_get vector ∧ bv_nargs env = vc_count vector ∧
    bv_guard env = recursion_enter_t e ∧ bv_leave env = recursion_leave_t e.

  Definition echo_recursion_code : iProp Σ :=
    (recursion_entries e ∗ fntbl_entry (recursion_leave_t e) impl__Py_LeaveRecursiveCallTstate)%I.

  Definition echo_report check :=
    recursion_rejection check bare e t (bv_context env) q echo_context n.

  Lemma link_budget_dispatch check slot :
    echo_symbols_agree -> ordinary_budget n ->
    (0 <= n -> forall w, check w (Returned tt) w) ->
    echo_dispatch_code retain vector env tls checker slot -∗ echo_recursion_code -∗
    echo_report check -∗ thread_get runtime (vc_get vector) t ∗
    echo_dispatch γ η ptr outside echo_outer echo_inner ordinary method retain check
      echo_token vector env t slot.
  Proof.
    iIntros ((Hget & Hcount & Hguard & Hleave) Hbudget Hcheck)
      "Hcode [Henter Hleave] Hreport".
    iDestruct (function_thread_access γ η ptr outside class_of class tls t
      (λ err, (recursion_cells t n 0 ∗ echo_token ∗ extra err)%I)) as "[Htls Hindicator]".
    iApply (link_echo_dispatch γ η ptr outside echo_outer echo_inner ordinary method
      retain check echo_token vector env tls t checker slot (λ _ : W, class) Hget Hcount
      with "Hcode Htls Hindicator [Henter Hreport] [Hleave]").
    - rewrite /bv_recursion Hguard.
      by iApply (budget_enter check runtime nested bare e t (bv_context env) q echo_context n
        function_outer function_inner Hbudget Hcheck with "Henter Hreport").
    - rewrite Hleave.
      by iApply (budget_leave runtime nested bare e t (bv_context env) q echo_context n
        function_outer function_inner Hbudget with "Hleave").
  Qed.

  (* With a nonnegative counter the same argument covers both the
     native entry and the Stable ABI client, without a formatter. *)
  Definition echo_caller_code (vector_api : option loc) call slot : iProp Σ :=
    match vector_api with
    | None => echo_vector_code retain vector env tls checker call slot
    | Some api => echo_client_code retain vector env tls checker call api slot
    end.

  Definition echo_model_code (vector_api : option loc) call slot : iProp Σ :=
    (vector_model_code tls vector checker ∗ echo_handler_code retain env slot ∗
      match vector_api with
      | None => fntbl_entry call (onearg_body vector)
      | Some api => fntbl_entry call (impl_client_one api) ∗ fntbl_entry api (vector_body vector)
      end)%I.

  Lemma link_echo_model vector_api call slot :
    echo_model_code vector_api call slot -∗ echo_caller_code vector_api call slot.
  Proof.
    iIntros "(Hvector & Hhandler & Hentry)".
    iPoseProof (link_vector_model with "Hvector") as "Hcode".
    destruct vector_api; [iDestruct "Hentry" as "[$ $]"|]; by iFrame.
  Qed.

  Lemma link_budget_echo vector_api call slot :
    echo_symbols_agree -> 0 <= n <= max_int i32 ->
    echo_caller_code vector_api call slot -∗ echo_recursion_code -∗
    echo_source γ η ptr outside echo_outer echo_inner ordinary method retain (succeed tt)
      echo_token vector env t (bool_decide (vector_api = None)) call slot.
  Proof.
    iIntros (Hnames Hn) "Hcall Hrec".
    have Hbudget : ordinary_budget n by rewrite /ordinary_budget; lia.
    iAssert (echo_report (succeed tt)) as "Hreport".
    { rewrite /echo_report /recursion_rejection bool_decide_false; [done|lia]. }
    destruct vector_api as [api|].
    - iDestruct "Hcall" as "(Hclient & Hapi & Hcode)".
      iPoseProof (link_budget_dispatch (succeed tt) slot Hnames Hbudget ltac:(done)
        with "Hcode Hrec Hreport") as "H".
      by iApply (client_echo_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ call api slot
        with "[$Hclient $Hapi $H]").
    - iDestruct "Hcall" as "[Hapi Hcode]".
      iPoseProof (link_budget_dispatch (succeed tt) slot Hnames Hbudget ltac:(done)
        with "Hcode Hrec Hreport") as "H".
      by iApply (native_echo_source with "[$Hapi $H]").
  Qed.
End Budget.
