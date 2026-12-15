From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text SourceLine SyntaxLocation.
From SnakeEyes.Iris Require Import Contract Reference.
Local Open Scope Z_scope.

Section Syntax.
  Context {Σ : gFunctors} {W O E N V R : Type}.
  Variable src : source_model W O E.
  Variable model : location_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable name : N -> option text -> iProp Σ.
  Variable integer : V -> Z -> Prop.
  Variable output : option O -> R -> iProp Σ.

  (* An encoding probe can produce a name and an exception together.
     Track the returned reference and pending exception independently. *)
  Definition program_spec (entry : binding Σ (N * V) R) : iProp Σ :=
    (□ ∀ p v raw line w, ⌜integer v line⌝ -∗ name p raw -∗ runtime w None -∗
       run entry (p,v) (λ r, name p raw ∗ ∃ found err after,
         ⌜program_text src raw line w found err after⌝ ∗
         output found r ∗ runtime after err))%I.

  Lemma run_no_line entry p v raw line w :
    integer v line -> raw = None \/ line <= 0 ->
    program_spec entry -∗ name p raw -∗ runtime w None -∗
    run entry (p,v) (λ r, name p raw ∗ output None r ∗ ∃ after,
        ⌜program_text src raw line w None None after⌝ ∗ runtime after None)%I.
  Proof.
    iIntros (Hv Habsent) "#Hentry Hp Hw".
    iApply (run_wand with "(Hentry [//] Hp Hw)"). iIntros (r) "[$ H]".
    iDestruct "H" as (found err after Hprogram) "[Href Hw]".
    destruct (no_line _ _ _ _ _ _ _ Habsent Hprogram) as [-> ->].
    iFrame "Href". iExists after. by iFrame.
  Qed.

  Definition updated p raw line col w e : iProp Σ :=
    (name p raw ∗ ∃ after, ⌜location model e raw line col w after⌝ ∗ runtime after (Some e))%I.

  Definition location_spec (entry : binding Σ (N * V) unit) : iProp Σ :=
    (□ ∀ p v raw line w e, ⌜integer v line ∧ usable model raw w e⌝ -∗
       name p raw -∗ runtime w (Some e) -∗
       run entry (p,v) (λ _, updated p raw line (-1) w e))%I.

  Definition column_spec (entry : binding Σ (N * V * V) unit) : iProp Σ :=
    (□ ∀ p v z raw line col w e, ⌜integer v line ∧ integer z col ∧ usable model raw w e⌝ -∗
       name p raw -∗ runtime w (Some e) -∗
       run entry (p,v,z) (λ _, updated p raw line col w e))%I.

  Variable reference : option E -> R -> iProp Σ.

  (* Transferring the indicator immediately after annotation gives the
     original exception, even if an attribute setter raised. *)
  Definition captured p raw w e r : iProp Σ :=
    (name p raw ∗ reference (Some e) r ∗ ∃ after,
      ⌜location model e raw 1 (-1) w after⌝ ∗ runtime after None)%I.

  Lemma run_capture entry take p raw one w e :
    integer one 1 -> usable model raw w e ->
    location_spec entry -∗ take_spec runtime reference take -∗
    name p raw -∗ runtime w (Some e) -∗
    run entry (p,one) (λ _, run take tt (captured p raw w e)).
  Proof.
    iIntros (Hone Hsafe) "#Hentry #Htake Hp Hw".
    iPoseProof ("Hentry" $! p one raw 1 w e with "[] Hp Hw") as "Hcall"; first done.
    iApply (run_wand with "Hcall"). iIntros (_) "[Hp H]".
    iDestruct "H" as (after Hlocation) "Hw".
    iApply (run_wand with "(Htake Hw)"). iIntros (r) "[Href Hw]".
    iFrame "Hp Href". iExists after. by iFrame.
  Qed.
End Syntax.
