From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls CallFrame CallDispatch.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls CallFrame.

Section Dispatch.
  Context {Σ : gFunctors} {W O A E : Type}.
  Variable base : call_model W O E.
  Variable plan : application_plan W O A E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable frame : A -> iProp Σ.
  Local Notation entry := (binding Σ (O * A) (api_result O E)).
  Local Notation choice := (call_choice base plan).
  Local Notation action := (O -> A -> effect W O E)%type.

  (* Frame validity is a precondition at the point of entry. A callback
     may mutate a keyword dictionary or invalidate a shape observation. *)
  Definition guarded_call_spec (valid : W -> O -> A -> Prop) (apply : action)
      (call : entry) : iProp Σ :=
    (□ ∀ f a w, ⌜valid w f a⌝ -∗ hold f -∗ frame a -∗ runtime w None -∗
      run_effect runtime call (f,a) (apply f a) w
        (λ out _, hold f ∗ frame a ∗ success_refs hold out))%I.

  Lemma guard_call valid apply call :
    item_call_spec runtime hold frame hold apply call -∗ guarded_call_spec valid apply call.
  Proof. iIntros "#H !>" (f a w _) "Hf Ha Hw". by iApply ("H" with "Hf Ha Hw"). Qed.

  Variable valid : W -> O -> A -> Prop.
  Definition branch_valid kind w f a := valid w f a ∧ choice f a w = kind.

  Lemma implement_dispatch existing read steps :
    item_choice_spec runtime hold frame choice read -∗
    (□ ∀ k, guarded_call_spec (branch_valid k) (call_step plan existing k) (steps k)) -∗
    guarded_call_spec valid (evaluate_call base plan existing) (item_selection read steps).
  Proof.
    iIntros "#Hread #Hsteps !>" (f a w Hvalid) "Hf Ha Hw".
    iApply (run_wand read with "(Hread Hf Ha Hw)"). iIntros (kind) "(-> & Hf & Ha & Hw)".
    iApply ("Hsteps" $! (choice f a w) f a w with "[] Hf Ha Hw"). by iPureIntro.
  Qed.
End Dispatch.

Section Packed.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable base : call_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation frame := (packed_refs hold).
  Local Notation valid := (λ w (_ : O), packed_valid base w).

  Definition packed_call_spec :=
    guarded_call_spec runtime hold frame valid (packed_call base).

  Variable plan : application_plan W O (packed_args O) E.

  Lemma implement_packed_dispatch read steps :
    item_choice_spec runtime hold frame (call_choice base plan) read -∗
    (□ ∀ k, guarded_call_spec runtime hold frame (branch_valid base plan valid k)
      (call_step plan (packed_call base) k) (steps k)) -∗
    guarded_call_spec runtime hold frame valid (packed_call (installed_calls base plan))
      (item_selection read steps).
  Proof.
    iIntros "#Hread #Hsteps".
    iPoseProof (implement_dispatch base plan runtime hold frame valid (packed_call base)
      read steps with "Hread Hsteps") as "#Hcall".
    iIntros "!>" (f a w Hv) "Hf Ha Hw".
    iApply (run_wand (item_selection read steps) with "(Hcall [//] Hf Ha Hw)").
    iIntros (out) "H". iDestruct "H" as (after Haction) "[Hrefs Hw]".
    iExists after. iFrame. iPureIntro. by apply installed_exact.
  Qed.

  Lemma preserve_existing call :
    packed_call_spec call -∗
    guarded_call_spec runtime hold frame (branch_valid base plan valid ExistingCall)
      (call_step plan (packed_call base) ExistingCall) call.
  Proof. iIntros "#H !>" (f a w [Hv _]) "Hf Ha Hw". by iApply ("H" with "[//] Hf Ha Hw"). Qed.
End Packed.
