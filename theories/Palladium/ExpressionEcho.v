From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing Result Effects Interop NativeExamples.
From SnakeEyes.Iris Require Import Contract Effects Ownership RootList Collection GraphBootstrap
  Size Methods Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding Expression
  ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionInterop ExpressionTyping ExpressionSafety ExpressionCalls.

Definition caller_inputs {Id} (f x : Id) := [ObjectValue f; ObjectValue x].

Section Call.
  Context {W Frame Native : Type}
    `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation runtime δ := (physical δ (graph_runtime heap γ id extra)).
  Local Notation hold := (root γ).
  Local Notation table := (Pools (Id:=Id) [] []).

  (* Verify the abstract echo service against every successor of the
     transition binding. Allocate a distinct reference to the very
     same identity while the callable and input loans are both live. *)
  Lemma echo_entry k δ :
    unary_entry m k succeed ->
    ⊢ body_spec m (runtime δ) hold k (call_entry m δ).
  Proof.
    iIntros (Hentry). iIntros "!>" (f xs w Hk) "Hf Hargs [Ht [Hstate Hextra]]".
    destruct (Hentry _ _ _ Hk) as (x & Hxs & Hbody). subst xs.
    iExists w. iFrame "Ht". iSplit.
    { iPureIntro. exists (Returned x), w. by apply (call_unary _ _ _ _ _ _ _ _ Hentry Hk). }
    iIntros (out after Hstep) "Ht".
    apply (call_unary _ _ _ _ _ _ _ _ Hentry Hk) in Hstep as [-> ->].
    iDestruct "Hstate" as (rs) "[Hs _]".
    iEval (rewrite /positional_refs big_sepL_singleton) in "Hargs".
    iMod (root_duplicate with "Hs Hargs") as "(Hs & Hx & Hy)".
    iModIntro. iExists w. iSplit; first by iPureIntro; apply Hbody.
    rewrite /positional_refs big_sepL_singleton. iFrame "Hf Hx Hy Ht Hextra".
    iExists _. by iFrame.
  Qed.

  Variable api : expression_runtime W Id.
  Hypothesis Hapi : call_object api = call m.

  Theorem type_local_call (policy : root_policy Σ W Id) f x w post :
    (⊢ supports_expression γ heap policy [x;f;f;x] w (lift_value ObjectValue (call m f [x]))) ->
    (forall out after, call m f [x] w out after -> post (tagged_exit ObjectValue out) after) ->
    expression_typed api table (caller_inputs f x) γ heap policy
      post [] caller_code w.
  Proof.
    intros Hcall Hpost. unfold caller_code.
    eapply type_local with (v:=ObjectValue f); first done.
    eapply type_local with (v:=ObjectValue x); first done.
    apply TypeInstruction.
    - rewrite -Hapi in Hcall. exact Hcall.
    - intros v after Hrun. constructor.
      change (lift_value ObjectValue (call_object api f [x]) w (Returned v) after) in Hrun.
      rewrite Hapi lift_value_exact in Hrun. destruct Hrun as (out & Hstep & Heq).
      rewrite Heq. by apply Hpost.
    - intros e after Hrun.
      change (lift_value ObjectValue (call_object api f [x]) w (Raised e) after) in Hrun.
      rewrite Hapi lift_value_exact in Hrun. destruct Hrun as (out & Hstep & Heq).
      rewrite Heq. by apply Hpost.
  Qed.

  Theorem type_local_invocation f x w post :
    call_at γ heap extra m f [x] w ->
    (forall out after, call m f [x] w out after -> post (tagged_exit ObjectValue out) after) ->
    expression_typed api table (caller_inputs f x) γ heap (private_roots extra)
      post [] caller_code w.
  Proof.
    intros Hcall Hpost. apply type_local_call; last done.
    exact (supports_call_at γ heap extra m f [x] [f;x] w Hcall).
  Qed.

  Corollary type_echo k f x w :
    unary_entry m k succeed -> resolve m f [x] w = k ->
    expression_typed api table (caller_inputs f x) γ heap (private_roots extra)
      (λ out after, out = Returned (ObjectValue x) ∧ after = w) [] caller_code w.
  Proof.
    intros Hentry Hk. apply type_local_invocation.
    - apply (use_body_spec _ _ _ _ _ _ _ _ Hk). intros δ. by apply echo_entry.
    - intros out after Hr. by apply (call_unary _ _ _ _ _ _ _ _ Hentry Hk) in Hr as [-> ->].
  Qed.
End Call.

(* A caller opening the postcondition obtains two distinct tokens,
   including when the callable itself aliases the argument. *)
Lemma echo_references {W} `{Countable Id, !objectsG Σ Id} γ
    (heap : W -> object_heap Id) extra f x w :
  protected_frame γ heap (private_roots (Σ:=Σ) extra)
    (result_roots (Returned (ObjectValue x)) ++
      input_roots (Pools [] []) (caller_inputs f x)) w None -∗
    root γ f ∗ root γ x ∗ root γ x ∗ extra w None ∗
      ∃ rs, object_store γ (heap w) rs ∗ ⌜2 ≤ multiplicity x rs⌝.
Proof.
  iIntros "[Hstate Hroots]". iDestruct "Hstate" as (rs) "[Hs Hmore]".
  iEval (rewrite /list_roots /result_roots /input_roots /pool_roots /caller_inputs /stack_roots /value_roots /=) in "Hroots".
  iDestruct "Hroots" as "(Hresult & Hf & Hx & _)".
  iDestruct (aliases_count with "Hs Hresult Hx") as %Hcount.
  iFrame "Hresult Hf Hx Hmore". iExists _. by iFrame.
Qed.

Definition caller_resources (W Id : Type) `{Countable Id} : gFunctors :=
  #[invΣ; objectsΣ Id; ghost_varΣ (machine_state W Id)].

Section Caller.
  Context {W Frame : Type} `{Countable Id}.
  Variable identify : Id -> W -> destination Frame callback.
  Variable execute : Frame -> positional W Id Id.
  Variable fallback : positional W Id Id.
  Variable api : expression_runtime W Id.
  Variable heap : W -> object_heap Id.
  Local Notation m := (registry identify execute fallback).
  Local Notation table := (Pools (Id:=Id) [] []).
  Local Notation resources := (caller_resources W Id).
  Hypothesis Hapi : call_object api = call m.

  Theorem echo_safe f x w :
    heap_closed (heap w) -> live (heap w) f -> live (heap w) x ->
    identify f w = NativeEntry Echo ->
    adequate (Λ:=expression_machine api table (caller_inputs f x)) NotStuck
      (Evaluating [] caller_code) (w,None)
      (expression_exit table heap (λ r after, r = Returned (ObjectValue x) ∧ after = w)
        (caller_inputs f x)).
  Proof.
    intros Hclosed Hf Hx Hentry. apply (expression_safe _ _ _ _ resources).
    iMod (bootstrap_graph (heap w) ∅ Hclosed) as (γ) "([Hs Hfacts] & _ & _)".
    { intros y. by rewrite gmultiset_elem_of_empty. }
    iMod (acquire_list_roots _ _ _ [f;x] with "Hs") as "[Hs Hboth]".
    { by repeat constructor. }
    set (extra := λ (next : W) (_ : option Id),
      (group_facts γ (records (heap next)) : iProp resources)).
    iModIntro. iExists γ, (private_roots extra). iSplit.
    - by iApply (recover_ledger with "Hs Hfacts Hboth").
    - iPureIntro. apply (type_echo m _ _ _ api Hapi (NativeEntry Echo)).
      + apply registered_echo.
      + by rewrite select_one.
  Qed.
End Caller.
