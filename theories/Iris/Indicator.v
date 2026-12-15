From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception.
From SnakeEyes.Iris Require Import Contract Reference.

Section Indicator.
  Context {Σ : gFunctors} {W E V H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> H.
  Variable denotes : V -> option H -> Prop.

  Definition observed w err v := denotes v (option_map (exception_type w) err).

  Definition occurred_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗
      run entry tt (λ v, ⌜observed w err v⌝ ∗ runtime w err))%I.

  Variable release : E -> W -> W -> Prop.

  Definition clear_spec (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ run entry tt (λ _,
      ∃ after, ⌜clear_effect release err w after⌝ ∗ runtime after None))%I.

  Lemma run_clear_probe clear probe w err :
    clear_spec clear -∗ occurred_spec probe -∗ runtime w err -∗
    run clear tt (λ _, run probe tt (λ v, ⌜denotes v None⌝ ∗
      ∃ after, ⌜clear_effect release err w after⌝ ∗ runtime after None))%I.
  Proof.
    iIntros "#Hclear #Hprobe Hw". iApply (run_wand with "(Hclear Hw)").
    iIntros (_) "H". iDestruct "H" as (after Hstep) "Hw".
    iApply (run_wand with "(Hprobe Hw)"). iIntros (v) "[$ Hw]". iExists after. by iFrame.
  Qed.

  Lemma run_restore_probe {X} (reference : option E -> X -> iProp Σ)
      (replace : option E -> E -> W -> W -> Prop) get put probe w err :
    take_spec runtime reference get -∗ replace_spec runtime reference replace put -∗
    occurred_spec probe -∗ runtime w err -∗
    run get tt (λ x, run put x (λ _, run probe tt
      (λ v, ⌜observed w err v⌝ ∗ runtime w err)))%I.
  Proof.
    iIntros "Hget Hput #Hprobe Hw".
    iPoseProof (take_replace runtime reference replace get put w err with "Hget Hput Hw") as "H".
    iApply (run_wand with "H"). iIntros (x) "H".
    iApply (run_wand with "H"). iIntros (_) "Hw". by iApply "Hprobe".
  Qed.

  Context {O R A : Type}.
  Variable argument : A -> O -> iProp Σ.
  Variable action : O -> effect W R E.

  (* A sentinel can also be a successful value. Inspect the indicator in
     the world returned by the conversion and keep its exception intact. *)
  Lemma run_probe invoke probe p x w :
    unary_spec runtime argument action invoke -∗ occurred_spec probe -∗
    argument p x -∗ runtime w None -∗
    run invoke p (λ out, run probe tt (λ v, argument p x ∗ ∃ after,
      ⌜action x w out after ∧ observed after (pending_error out) v⌝ ∗
      runtime after (pending_error out)))%I.
  Proof.
    iIntros "Hinvoke #Hprobe Hp Hw".
    iApply (run_unary with "Hinvoke Hp Hw"). iIntros (out after Hstep) "Hp Hw".
    iApply (run_wand with "(Hprobe Hw)"). iIntros (v) "[%Hv Hw]".
    iFrame "Hp". iExists after. by iFrame.
  Qed.
End Indicator.
