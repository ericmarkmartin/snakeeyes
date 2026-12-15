From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Writer.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob.

(* Each recursive invocation owns its own private writer. The binding
   returns the written text as a logical result. No C pointer to the
   private buffer, or aliasing of that buffer, is visible to clients. *)
Record services (Σ : gFunctors) (R O E : Type) := Services {
  start : program Σ R;
  close : binding Σ R (api_result O E);
  abandon : binding Σ R unit
}.
Arguments Services {Σ R O E} _ _ _.
Arguments start {Σ R O E} _.
Arguments close {Σ R O E} _.
Arguments abandon {Σ R O E} _.

Section Writer.
  Context {Σ : gFunctors} {W O E R : Type}.
  Variable m : writer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable private : R -> text -> iProp Σ.
  Variable damaged : R -> text -> iProp Σ.
  Variable svc : services Σ R O E.
  Local Notation result := (api_result O E).
  Local Notation fragment := (api_result text E).
  Local Notation step := (R -> program Σ fragment).

  Definition recoverable r prefix := (private r prefix ∨ damaged r prefix)%I.
  Definition state r prefix (out : fragment) :=
    match out with
    | Returned data => private r (prefix ++ data)
    | Raised _ => recoverable r prefix
    end.

  Definition start_spec :=
    (□ ∀ w, runtime w None -∗ run (start svc) tt (λ r, private r [] ∗ runtime w None))%I.
  Definition close_spec :=
    (□ ∀ r prefix w, private r prefix -∗ runtime w None -∗
      run_effect runtime (close svc) r (Writer.finish m prefix) w
        (λ out _, success_refs hold out))%I.
  Definition abandon_spec :=
    (□ ∀ r prefix e w, recoverable r prefix -∗ runtime w (Some e) -∗
      run (abandon svc) r (λ _, ∃ final, ⌜Writer.discard m prefix e w final⌝ ∗
        runtime final (Some e)))%I.
  Definition spec := (start_spec ∗ close_spec ∗ abandon_spec)%I.

  Definition step_spec (action : instruction W E) (loan : iProp Σ) (code : step) :=
    (□ ∀ r prefix w, loan -∗ private r prefix -∗ runtime w None -∗
      run_effect runtime (code r) tt (action prefix) w
        (λ out _, loan ∗ state r prefix out))%I.

  Fixpoint write_all (steps : list step) (r : R) : program Σ result :=
    match steps with
    | [] => invoke (close svc) r finish
    | job :: rest => invoke (job r) tt (λ out, match out with
        | Returned _ => write_all rest r
        | Raised e => invoke (abandon svc) r (λ _, finish (Raised e))
        end)
    end.

  Definition execute steps := invoke (start svc) tt (write_all steps).

  Context {A : Type}.
  Variable action : A -> instruction W E.
  Variable loan : A -> iProp Σ.
  Variable code : A -> step.
  Definition loans (ps : list A) := ([∗ list] p ∈ ps, loan p)%I.

  Lemma loop ps r prefix w :
    close_spec -∗ abandon_spec -∗ (□ ∀ p, step_spec (action p) (loan p) (code p)) -∗
    loans ps -∗ private r prefix -∗ runtime w None -∗
    run_effect runtime (write_all (code <$> ps) r) tt (Writer.run m (action <$> ps) prefix) w
      (λ out _, loans ps ∗ success_refs hold out).
  Proof.
    iIntros "#Hclose #Habort #Hstep". iInduction ps as [|p more] "IH" forall (prefix w).
    - iIntros "Hloans Hr Hw". by iApply (run_effect_frame with "Hloans (Hclose Hr Hw)").
    - iIntros "[Hp Hmore] Hr Hw".
      iPoseProof ("Hstep" $! p r prefix w with "Hp Hr Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (mid Hjob) "[[Hp Hr] Hw]". destruct out as [data|e].
      + iApply (run_wand with "(IH Hmore Hr Hw)"). iIntros (out) "H".
        iDestruct "H" as (final Hrest) "[[Hmore Hout] Hw]".
        iExists final. iSplit; first by iPureIntro; exists (Returned data),mid.
        rewrite /loans big_sepL_cons. by iFrame.
      + iApply (run_wand with "(Habort Hr Hw)"). iIntros (_) "H".
        iDestruct "H" as (final Hdrop) "Hw". iExists final.
        iSplit; first by iPureIntro; exists (Raised e),mid.
        rewrite /loans big_sepL_cons. by iFrame.
  Qed.

  Theorem prepare ps :
    spec -∗ (□ ∀ p, step_spec (action p) (loan p) (code p)) -∗
    loans ps -∗ ready runtime hold (Job (Writer.format m (action <$> ps))
      (execute (code <$> ps)) (loans ps)).
  Proof.
    iIntros "(#Hstart & #Hclose & #Habort) #Hstep Hloans" (w) "Hw".
    iApply (run_wand with "(Hstart Hw)"). iIntros (r) "[Hr Hw]".
    by iApply (loop with "Hclose Habort Hstep Hloans Hr Hw").
  Qed.
End Writer.
