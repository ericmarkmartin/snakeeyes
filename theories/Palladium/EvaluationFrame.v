From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Evaluation Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument Interop Loan
  Publication ObjectCall Evaluation.
From SnakeEyes.Palladium Require Import EvaluationEntry.

Section Dispatch.
  Context {Σ : gFunctors} {W A Id Frame Native : Type}.
  Variable engine : evaluator W A Id Id.
  Variable path : A -> activation_path Frame Id.
  Variable m : call_semantics W Id Id Frame Native.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation result := (api_result Id Id).
  Local Notation selected := (activation_selected path m).
  Local Notation f a := (path_function (path a)).
  Local Notation xs a := (path_values (path a)).

  Definition active_loans a := (hold (f a) ∗ positional_refs hold (xs a))%I.
  Definition activation_spec (run_frame : binding Σ A result) : iProp Σ :=
    (□ ∀ a w, ⌜selected a w⌝ -∗ active_loans a -∗ runtime w None -∗
      run_effect runtime run_frame a (eval_frame engine a) w
        (λ out _, active_loans a ∗ success_refs hold out))%I.

  Definition activation_binding (invoke : binding Σ (Id * list Id) result) :=
    reindex_binding invoke (λ a, (f a,xs a)).

  Theorem implement_activation invoke :
    activation_routes engine path m ->
    call_spec m runtime hold invoke -∗ activation_spec (activation_binding invoke).
  Proof.
    intros Hroute. iIntros "#H !>" (a w Hselect) "[Hf Hargs] Hw".
    iApply (run_wand invoke with "(H Hf Hargs Hw)").
    iIntros (out) "Hres". iDestruct "Hres" as (u Hcall) "[(Hf & Hargs & Hr) Hu]".
    iExists u. iFrame. iPureIntro. by apply Hroute.
  Qed.

  Context {H V Handle : Type}.
  Variable receiver : H -> Id -> iProp Σ.
  Variable denotes : V -> option Handle -> Prop.
  Variable owns : Handle -> Id -> iProp Σ.
  Variable publish : binding Σ result V.

  (* The runtime projects an authorized frame handle to the exact
     activation in the current world. It also lends the callable and
     argument occurrences. Returning those loans closes the handle. *)
  Definition inspect_spec (inspect : binding Σ H A) : iProp Σ :=
    (□ ∀ h obj a w, ⌜may_enter engine w obj a 0 None⌝ -∗ receiver h obj -∗ runtime w None -∗
      run inspect h (λ actual, ⌜actual = a ∧ selected a w⌝ ∗ active_loans a ∗
        (active_loans a -∗ receiver h obj) ∗ runtime w None))%I.

  Theorem implement_frame inspect enter :
    inspect_spec inspect -∗ activation_spec enter -∗ publication_spec runtime hold denotes owns publish -∗
    frame_spec engine runtime receiver
      (owned_binding denotes owns (publish_binding (loan_binding inspect enter) publish)).
  Proof.
    iIntros "#Hinspect #Henter #Hpub !>" (h obj a w Hallowed) "Hh Hw".
    iApply (publish_run runtime hold denotes owns (loan_binding inspect enter) publish h
      (eval_frame engine a) w (λ _ _, receiver h obj) with "Hpub").
    iApply (run_wand inspect with "(Hinspect [//] Hh Hw)").
    iIntros (actual) "([-> %Hselect] & Hactive & Hreturn & Hw)".
    iApply (run_effect_wand with "(Henter [//] Hactive Hw)").
    iIntros (out u _) "[Hactive $]". by iApply "Hreturn".
  Qed.
End Dispatch.
