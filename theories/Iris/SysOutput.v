From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StringFormat SysOutput.
From SnakeEyes.Iris Require Import Contract.

Section Output.
  Context {Σ : gFunctors} {W O E S : Type}.
  Variable m : output_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable source : S -> text -> iProp Σ.

  Definition post which channel p q fmt pat arg w saved : iProp Σ :=
    (source p fmt ∗ source q arg ∗ ∃ after,
      ⌜output m which channel pat arg saved w after⌝ ∗ runtime after saved)%I.

  Definition spec which channel (entry : binding Σ (S * S) unit) : iProp Σ :=
    (□ ∀ p q fmt pat arg w saved, ⌜parse fmt = Some pat⌝ -∗
      source p fmt -∗ source q arg -∗ runtime w saved -∗
      run entry (p,q) (λ _, post which channel p q fmt pat arg w saved))%I.

  Definition paired_post p q fmt pat arg w saved : iProp Σ :=
    (source p fmt ∗ source q arg ∗ ∃ mid after,
      ⌜output m Write Stdout pat arg saved w mid ∧
        output m Format Stderr pat arg saved mid after⌝ ∗ runtime after saved)%I.

  (* The second lookup starts in the world left by the first write
     and its finalizers. Both argument loans remain available and
     the incoming exception is restored between the two calls. *)
  Lemma run_mirror first next p q fmt pat arg w saved :
    parse fmt = Some pat ->
    spec Write Stdout first -∗ spec Format Stderr next -∗
    source p fmt -∗ source q arg -∗ runtime w saved -∗
    run first (p,q) (λ _, run next (p,q) (λ _, paired_post p q fmt pat arg w saved)).
  Proof.
    iIntros (Hfmt) "#Hfirst #Hnext Hp Hq Hw".
    iPoseProof ("Hfirst" $! p q fmt pat arg w saved with "[//] Hp Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "(Hp & Hq & H)".
    iDestruct "H" as (mid Hfirst) "Hw".
    iPoseProof ("Hnext" $! p q fmt pat arg mid saved with "[//] Hp Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "($ & $ & H)".
    iDestruct "H" as (after Hnext) "Hw". iExists mid, after. by iFrame.
  Qed.
End Output.
