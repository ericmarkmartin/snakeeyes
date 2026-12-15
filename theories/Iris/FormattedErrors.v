From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text StringFormat FormattedErrors.
From SnakeEyes.Iris Require Import Contract Effects Reference Raise.
Local Open Scope Z_scope.

Section Errors.
  Context {Σ : gFunctors} {W O E H P A : Type}.
  Variable m : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable source : P -> text -> iProp Σ.
  Variable cursor : A -> P -> iProp Σ.

  Definition inputs h p q args cls fmt value : iProp Σ :=
    (receiver h cls ∗ source p fmt ∗ source q value ∗ cursor args q)%I.

  (* PyErr_Format accepts an existing pending exception and replaces
     it. The caller recovers the cursor because Unicode uses a copy. *)
  Definition error_spec (entry : binding Σ (H * P * P * A) unit) : iProp Σ :=
    (□ ∀ h p q args cls fmt pat value saved w, ⌜parse fmt = Some pat⌝ -∗
      inputs h p q args cls fmt value -∗ runtime w saved -∗
      run entry (h,p,q,args) (λ _, inputs h p q args cls fmt value ∗
        pending_post runtime (raise_format m cls pat value) saved w))%I.

  Context {V : Type}.
  Variable reference : option E -> V -> iProp Σ.

  Definition captured h p q args cls fmt pat value saved w z : iProp Σ :=
    (inputs h p q args cls fmt value ∗
      ∃ e final, ⌜raise_format m cls pat value saved w e final⌝ ∗
        reference (Some e) z ∗ runtime final None)%I.

  Lemma run_capture entry take h p q args cls fmt pat value saved w :
    parse fmt = Some pat ->
    error_spec entry -∗ take_spec runtime reference take -∗
    inputs h p q args cls fmt value -∗ runtime w saved -∗
    run entry (h,p,q,args)
      (λ _, run take tt (captured h p q args cls fmt pat value saved w)).
  Proof.
    iIntros (Hfmt) "#Hapi #Htake Hinputs Hw".
    iPoseProof ("Hapi" $! h p q args cls fmt pat value saved w
      with "[//] Hinputs Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "[Hinputs H]".
    iDestruct "H" as (e after Hraise) "Hw".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[Hr Hw]".
    iFrame "Hinputs". iExists e, after. by iFrame.
  Qed.
End Errors.

Section Warnings.
  Context {Σ : gFunctors} {W O E H P V : Type}.
  Variable m : warning_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable source : P -> text -> iProp Σ.
  Variable ssize : V -> Z -> Prop.

  Definition warning_spec which
      (entry : binding Σ (H * V * P * P) (api_result unit E)) : iProp Σ :=
    (□ ∀ h v p q obj level fmt pat value w,
      ⌜ssize v level ∧ 0 < level ∧ allowed m which obj w ∧ parse fmt = Some pat⌝ -∗
      live h obj -∗ source p fmt -∗ source q value -∗ runtime w None -∗
      run_effect runtime entry (h,v,p,q) (warn m which obj level pat value) w
        (λ _ _, live h obj ∗ source p fmt ∗ source q value))%I.

  Context {R : Type}.
  Variable reference : option E -> R -> iProp Σ.

  Definition warning_error p q fmt pat value w z : iProp Σ :=
    (source p fmt ∗ source q value ∗
      ∃ out final, ⌜warn m WarnFormat None 1 pat value w out final⌝ ∗
        reference (pending out) z ∗ runtime final None)%I.

  Lemma run_warning_error entry take null one p q fmt pat value w :
    ssize one 1 -> parse fmt = Some pat ->
    warning_spec WarnFormat entry -∗ take_spec runtime reference take -∗
    live null None -∗ source p fmt -∗ source q value -∗ runtime w None -∗
    run entry (null,one,p,q) (λ _, run take tt (warning_error p q fmt pat value w)).
  Proof.
    iIntros (Hone Hfmt) "#Hapi #Htake Hnull Hp Hq Hw".
    iPoseProof ("Hapi" $! null one p q None 1 fmt pat value w
      with "[] Hnull Hp Hq Hw") as "H".
    { iPureIntro. split; [done|]. split; [lia|]. done. }
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (final Hwarn) "[[_ [Hp Hq]] Hw]".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[Hr Hw]".
    iFrame "Hp Hq". iExists out, final. by iFrame.
  Qed.
End Warnings.
