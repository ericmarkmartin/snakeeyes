From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects VariadicCalls StackCall.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob.
Require SnakeEyes.Iris.BuildCall.

(* Conversion has a linear precondition. If no argument stack was
   obtained, the caller still owns that precondition, including every
   reference that would have been transferred. *)
Definition resources {Σ : gFunctors} (before after : iProp Σ) (used : bool) :=
  BuildCall.conditional before after used.

Section Conditional.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Variable before after target : iProp Σ.
  Variable relation : bool -> effect W O E.

  Definition post w (out : result) :=
    (∃ used final, ⌜relation used w out final⌝ ∗ resources before after used ∗
      target ∗ success_refs hold out ∗ runtime final (pending out))%I.

  Definition executes (code : program Σ result) :=
    (□ ∀ w, before -∗ target -∗ runtime w None -∗ run code tt (post w))%I.
End Conditional.

Record buffers (Σ : gFunctors) (E : Type) := Buffers {
  acquire : binding Σ nat (api_result unit E);
  return_area : binding Σ nat unit
}.
Arguments Buffers {Σ E} _ _.
Arguments acquire {Σ E} _.
Arguments return_area {Σ E} _.

Section Reserve.
  Context {Σ : gFunctors} {W Key Slot E : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable mem : stack_memory W E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable area : nat -> iProp Σ.
  Variable buf : buffers Σ E.
  Local Notation result := (api_result Id E).
  Local Notation step := (program Σ result).

  Definition acquire_spec :=
    (□ ∀ n w, ⌜5 < n⌝ -∗ runtime w None -∗
      run_effect runtime (acquire buf) n (reserve mem n) w
        (λ out _, success_refs (λ _, area n) out))%I.

  Definition free_spec :=
    (□ ∀ n err w, area n -∗ runtime w err -∗
      run (return_area buf) n (λ _, ∃ final, ⌜free mem n err w final⌝ ∗ runtime final err))%I.

  Definition start n (body : step) : step :=
    if bool_decide (n ≤ 5)%nat then body
    else invoke (acquire buf) n (λ allocation,
      match allocation with
      | Raised e => finish (Raised e)
      | Returned _ => invoke body tt (λ out,
          invoke (return_area buf) n (λ _, finish out))
      end).

  Theorem with_stack f jobs body before after target :
    acquire_spec -∗ free_spec -∗
    (□ (before -∗ target -∗ ready runtime hold
      (Job (process m replace f jobs) body (after ∗ target)))) -∗
    executes runtime hold before after target
      (StackCall.run m replace mem f jobs) (start (length jobs) body).
  Proof.
    iIntros "#Hget #Hfree #Hstart !>" (w) "Hin Hf Hw".
    rewrite /start. case_bool_decide as Hn.
    - iApply (run_wand with "(Hstart Hin Hf Hw)"). iIntros (out) "H".
      iDestruct "H" as (final Hcall) "[[[Hout Hf] Hr] Hw]".
      iExists true,final. iSplit; first by iPureIntro; apply local_stack.
      by iFrame.
    - iPoseProof ("Hget" $! (length jobs) w with "[] Hw") as "H"; first by iPureIntro; lia.
      iApply (run_wand with "H"). iIntros (alloc) "H".
      iDestruct "H" as (mid Halloc) "[Ha Hw]". destruct alloc as [[]|e].
      + iApply (run_wand with "(Hstart Hin Hf Hw)"). iIntros (out) "H".
        iDestruct "H" as (last Hcall) "[[[Hout Hf] Hr] Hw]".
        iApply (run_wand with "(Hfree Ha Hw)"). iIntros (_) "H".
        iDestruct "H" as (final Hfree) "Hw".
        iExists true,final. iSplit.
        * iPureIntro. rewrite /StackCall.run bool_decide_false //.
          exists (Returned tt),mid. split; first done. split; first done. by exists last.
        * by iFrame.
      + iExists false,mid. iSplit.
        * iPureIntro. by apply reserve_failure; split; [done|exists e].
        * by iFrame.
  Qed.
End Reserve.
