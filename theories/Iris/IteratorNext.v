From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Protocol Iteration IteratorDispatch.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Iteration
  Publication OptionalPublication ExceptionFilter.

Section Next.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable has : W -> O -> capability -> bool.
  Variable advance : O -> effect W (option O) E.
  Variable stop : E -> bool.
  Variable dismiss : E -> W -> W -> Prop.
  Local Notation result := (api_result (option O) E).
  Local Notation refs := (success_refs (accepted_ref hold)).
  Local Notation iterator := (iterator_next advance stop dismiss).
  Local Notation check x w := (supports CheckIterator (has w x) = true).

  Definition next_entry_spec (action : O -> effect W (option O) E)
      (entry : binding Σ H result) : iProp Σ :=
    (□ ∀ p x w, ⌜check x w⌝ -∗ receiver p x -∗ runtime w None -∗
      run_effect runtime entry p (action x) w (λ out _, receiver p x ∗ refs out))%I.

  Definition stop_test_spec := exception_test_spec runtime stop.
  Definition dismiss_stop_spec := exception_clear_spec runtime stop dismiss.
  Definition next_binding := @filter_binding Σ O E H.

  Lemma implement_next entry test clear :
    next_entry_spec advance entry -∗ stop_test_spec test -∗ dismiss_stop_spec clear -∗
    next_entry_spec iterator (next_binding entry test clear).
  Proof.
    iIntros "#Hentry #Htest #Hclear !>" (p x w Hiter) "Hp Hw".
    by iApply (run_filter runtime stop dismiss hold entry test clear p w (advance x)
      (receiver p x) with "Htest Hclear (Hentry [//] Hp Hw)").
  Qed.

  Lemma publish_next {V} (denotes : V -> option H -> Prop)
      (owns : H -> O -> iProp Σ) entry publish :
    next_entry_spec iterator entry -∗
    optional_publication_spec runtime hold denotes owns publish -∗
    generic_next_spec runtime receiver owns denotes has advance stop dismiss
      (publish_binding entry publish).
  Proof.
    iIntros "#Hentry #Hpub !>" (p x w Hiter) "Hp Hw".
    iApply (run_wand entry with "(Hentry [//] Hp Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "([Hp Hrefs] & Hw)".
    iApply (run_wand publish with "(Hpub Hrefs Hw)"). iIntros (value) "[Href Hw]".
    iFrame "Hp". iExists out, after. iFrame. iPureIntro. by apply iterator_next_exact.
  Qed.
End Next.
