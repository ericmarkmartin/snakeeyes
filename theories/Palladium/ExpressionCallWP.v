From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects Ownership RootList Size Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP
  Expression ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionInterop ExpressionWP.

Definition invoke_stack {Id} (f : Id) xs stack :=
  rev (ObjectValue <$> (f :: xs)) ++ stack.

Section Call.
  Context {W Frame Native : Type} `{Countable Id, !objectsG Σ Id, !invGS Σ,
    !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable post : expression_result Id -> W -> Prop.
  Variable m : call_semantics W Id Id Frame Native.
  Hypothesis linked : call_object api = call m.

  Local Notation machine := (expression_sequence api table inputs).
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).
  Local Notation hold := (root γ).
  Local Notation token := (machine_token (W := W) (Id := Id) δ).
  Local Notation policy := (private_roots extra).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation active := (active_roots table inputs).
  Local Notation caller := (input_roots table inputs).
  Local Notation final := (expression_post table inputs γ δ heap policy post).
  Local Notation run_program stack code := (sequential_wp machine δ (Evaluating stack code) final).

  Lemma invoke_shape f xs stack :
    let current := invoke_stack f xs stack in
    let op := InvokeObject (length xs) in
    instruction_effect api table inputs op current = lift_value ObjectValue (call m f xs) ∧
      drop (arity op) current = stack ∧ active current = rev (f :: xs) ++ active stack.
  Proof.
    intros current op. have Harity : arity op = length (ObjectValue <$> (f :: xs))
      by rewrite length_fmap.
    destruct (instruction_inputs api table inputs op _ stack Harity) as [Ha Hdrop].
    rewrite /current /invoke_stack Ha Hdrop /active_roots stack_roots_app ordered_roots -app_assoc fmap_cons /op.
    cbn [perform]. by rewrite /call_effect as_objects_values linked.
  Qed.

  (* Use the call capability with the current half-token, so it can
     be supplied by an enclosing Iris proof. This rule specifically
     requires the machine's transition binding for the nested call. *)
  Theorem wp_invoke_linked entry f xs stack code w :
    (∀ Φ, run entry (f,xs) Φ -∗ run (call_entry m δ) (f,xs) Φ) ->
    call_spec m runtime hold entry -∗
    token (w,None) -∗ frame (active (invoke_stack f xs stack)) w None -∗
    ▷ ((∀ x after, ⌜call m f xs w (Returned x) after⌝ -∗
           token (after,None) -∗ frame (active (ObjectValue x :: stack)) after None -∗
           run_program (ObjectValue x :: stack) code) ∧
        (∀ e after, ⌜call m f xs w (Raised e) after⌝ -∗ ⌜post (Raised e) after⌝)) -∗
    run_program (invoke_stack f xs stack) (InvokeObject (length xs) :: code).
  Proof.
    intros Htransition. destruct (invoke_shape f xs stack) as (Ha & Hdrop & Hroots).
    rewrite Hroots expose_ledger list_roots_app reverse_loans list_roots_cons.
    iIntros "#Hcall Ht [Hcore [[Hf Hxs] Hstack]] Hnext".
    iPoseProof ("Hcall" $! f xs w with "Hf Hxs [$Ht $Hcore]") as "Henter".
    iDestruct (Htransition with "Henter") as (start) "(Ht & %Henabled & Hreturn)".
    iApply (sequential_lift_later machine δ _ (start,None) with "Ht").
    { destruct Henabled as (r & after & Hrun).
      have Hmove : instruction_effect api table inputs (InvokeObject (length xs))
          (invoke_stack f xs stack) start (tagged_exit ObjectValue r) after.
      { rewrite Ha lift_value_exact. by exists r. }
      do 2 eexists. by apply InvokeStep. }
    iNext. iIntros (q τ Hstep) "Ht".
    apply invoke_step in Hstep as (r & after & Hrun & -> & ->).
    rewrite Ha lift_value_exact in Hrun. destruct Hrun as (out & Hrun & ->).
    have Hpending : pending (tagged_exit ObjectValue out) = pending out by destruct out.
    iEval (rewrite Hpending) in "Ht".
    iMod ("Hreturn" $! out after with "[//] Ht") as
      (actual Hactual) "((Hf & Hxs & Hresult) & Ht & Hcore)".
    iPoseProof (finish_loan γ heap extra out ((f :: xs) ++ active stack) actual
      with "Hcore [Hf Hxs Hstack] Hresult") as "Hframe".
    { rewrite list_roots_app list_roots_cons. by iFrame. }
    iMod (release_temporaries γ heap policy _ (f :: xs) _ _ _ with "Hframe") as "Hframe".
    destruct out as [x|e].
    - iModIntro. iDestruct "Hnext" as "[Hnext _]". cbn [tagged_exit expression_next].
      rewrite Hdrop. by iApply ("Hnext" $! x actual with "[//] Ht Hframe").
    - iMod (release_temporaries γ heap policy [e] (stack_roots stack) caller actual (Some e)
        with "Hframe") as "Hframe".
      iModIntro. iDestruct "Hnext" as "[_ Hnext]".
      iApply (sequential_done machine δ). iExists actual. iFrame.
      by iApply ("Hnext" $! e actual).
  Qed.

  Corollary wp_invoke_call f xs stack code w :
    call_spec m runtime hold (call_entry m δ) -∗
    token (w,None) -∗ frame (active (invoke_stack f xs stack)) w None -∗
    ▷ ((∀ x after, ⌜call m f xs w (Returned x) after⌝ -∗
           token (after,None) -∗ frame (active (ObjectValue x :: stack)) after None -∗
           run_program (ObjectValue x :: stack) code) ∧
        (∀ e after, ⌜call m f xs w (Raised e) after⌝ -∗ ⌜post (Raised e) after⌝)) -∗
    run_program (invoke_stack f xs stack) (InvokeObject (length xs) :: code).
  Proof. apply wp_invoke_linked. iIntros (Φ) "$". Qed.
End Call.
