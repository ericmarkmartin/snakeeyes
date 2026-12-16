From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Attributes Methods PathLookup.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Loan StorageRead Realization.

Section Lookup.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable attrs : attribute_model W Id Slot E.
  Variable disabled : Id -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable fetch : Id -> binding Σ Id (api_result (option Id) E).
  Local Notation result := (api_result (option Id) E).
  Local Notation owns := (success_refs (accepted_ref hold)).
  Local Notation find := (find_special attrs path_name).

  (* There is no temporary reference in this protocol for absence
     or a disabled method. Each usable bound target has its own root. *)
  Definition captures : iProp Σ :=
    (□ ∀ d x w, ⌜find w x = Some d⌝ -∗ hold x -∗ runtime w None -∗
      run_effect runtime (fetch d) x (capture attrs disabled d x) w
        (λ out _, hold x ∗ owns out))%I.

  Definition read := storage_read runtime (λ w x, Some (find w x)).
  Definition lookup_entry : binding Σ Id result.
  Proof.
    refine {| run := λ x Φ, run read x (λ d, match d with
      | Some desc => run (fetch desc) x Φ
      | None => Φ (Returned None)
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([d|]) "H"; [by iApply (run_wand with "H Hk")|by iApply "Hk"].
  Defined.

  Theorem implement_lookup :
    captures -∗ loan_operation runtime hold (accepted_ref hold) (lookup_path attrs disabled)
      lookup_entry.
  Proof.
    iIntros "#Hget !>" (x w) "Hx Hw".
    iApply (run_storage_read runtime (λ w x, Some (find w x)) w None
      x (find w x) _ eq_refl with "Hw"). iIntros "Hw".
    rewrite /lookup_path. destruct (find w x) as [d|] eqn:Hd.
    - by iApply ("Hget" with "[] Hx Hw").
    - iExists w. by iFrame.
  Qed.

  Lemma realize_lookup : (∀ d, realizable (fetch d)) -> realizable lookup_entry.
  Proof.
    iIntros (Hget x Φ) "H".
    iMod (realize_storage_read runtime (λ w x, Some (find w x)) x _ with "H") as ([d|]) "H".
    - by iApply Hget.
    - by iExists (Returned None).
  Qed.
End Lookup.
