From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP
  StackWP TokenAdequacy.

Section Stack.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Context `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable δ : gname.
  Variable m : call_semantics W Id E Frame Native.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation shared := (physical δ runtime).
  Local Notation entry := (stack_call p δ).
  Local Notation linked := (call_spec m shared hold entry).

  (* Dispatch itself takes a step. After that step, the selected body
     can call any entry, including itself, with no recursion bound. *)
  Theorem link_stack :
    select p = resolve m ->
    (□ ∀ k, linked -∗ body_spec m shared hold k (stack_body p δ k)) -∗
    linked.
  Proof.
    iIntros (Hselect) "#Hbodies". iLöb as "IH".
    iIntros "!>" (f xs w) "Hf Hxs [Ht Hr]".
    iIntros (ks Φ) "Hreturn".
    iApply (sequential_lift_later (stack_sequence p) δ _ (w,None) with "Ht").
    { do 2 eexists. apply EnterBody. }
    iNext. iIntros (q τ Hstep) "Ht".
    change (stack_step p (Dispatching f xs ks) (w,None) q τ) in Hstep.
    inversion Hstep; subst. rewrite Hselect. iModIntro.
    iPoseProof ("Hbodies" $! (resolve m f xs w) with "IH") as "#Hbody".
    iPoseProof ("Hbody" $! f xs w with "[//] Hf Hxs [$Ht $Hr]") as "H".
    by iApply ("H" $! ks Φ with "Hreturn").
  Qed.

  (* In the empty outer stack, returning consumes just the final
     administrative step. The token identifies the actual final state. *)
  Theorem run_stack f xs w (post : api_result Id E -> W -> Prop) :
    linked -∗ hold f -∗ positional_refs hold xs -∗ shared w None -∗
    (∀ out after, ⌜call m f xs w out after⌝ -∗ hold f -∗ positional_refs hold xs -∗
      success_refs hold out -∗ runtime after (pending out) -∗ ⌜post out after⌝) -∗
    stack_wp p δ (Dispatching f xs []) (λ out, ∃ after,
      machine_token δ (after,pending out) ∗ ⌜post out after⌝)%I.
  Proof.
    iIntros "#Hlink Hf Hxs Hstate Hpost".
    iPoseProof ("Hlink" $! f xs w with "Hf Hxs Hstate") as "H".
    iApply "H". iIntros (out) "H".
    iDestruct "H" as (after Hcall) "((Hf & Hxs & Hres) & Ht & Hr)".
    iApply (wp_finish p δ after with "Ht"). iIntros "Ht".
    iExists after. iFrame. by iApply ("Hpost" with "[//] Hf Hxs Hres Hr").
  Qed.
End Stack.

Section Safety.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Variable m : call_semantics W Id E Frame Native.
  Variable f : Id.
  Variable xs : list Id.
  Variable w : W.
  Variable post : api_result Id E -> W -> Prop.
  Context (Σ : gFunctors) `{!invGpreS Σ, !ghost_varG Σ (machine_state W E)}.

  Definition stack_start `{!invGS Σ} δ :=
    (|==> ∃ (runtime : W -> option E -> iProp Σ) (hold : Id -> iProp Σ),
       call_spec m (physical δ runtime) hold (stack_call p δ) ∗
       hold f ∗ positional_refs hold xs ∗ runtime w None ∗
       (∀ out after, ⌜call m f xs w out after⌝ -∗ hold f -∗ positional_refs hold xs -∗
        success_refs hold out -∗ runtime after (pending out) -∗ ⌜post out after⌝))%I.

  Theorem linked_stack_safe :
    (∀ `{!invGS Σ} δ, ⊢ stack_start δ) ->
    adequate (Λ:=stack_language p) NotStuck (Dispatching f xs []) (w,None)
      (λ out σ, σ.2 = pending out ∧ post out σ.1).
  Proof.
    intros Hsetup. apply (token_adequacy (stack_language p) Σ).
    iIntros (Hinv δ) "Ht". iApply (sequential_update (stack_sequence p) δ).
    iMod (Hsetup Hinv δ) as (runtime hold) "(Hlink & Hf & Hxs & Hr & Hpost)".
    iModIntro. iApply (sequential_wand (stack_sequence p) δ with "[-]").
    - by iApply (run_stack p δ m runtime hold f xs w post
        with "Hlink Hf Hxs [$Ht $Hr] Hpost").
    - iIntros (out) "H". iDestruct "H" as (after) "[Ht %Hpost]".
      iExists (after,pending out). by iFrame.
  Qed.
End Safety.
