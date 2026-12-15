From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects VectorArguments.
From SnakeEyes.Runtime Require Export TupleView.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase VectorArguments GraphRead.

Section Names.
  Context {Σ : gFunctors} `{Countable Id} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable heap : W -> object_heap Id.

  Definition tuple_reader_spec (read : binding Σ Id (list Id)) : iProp Σ :=
    (□ ∀ x xs w, ⌜read_tuple (heap w) x = Some xs⌝ -∗
      hold x -∗ runtime w None -∗ run read x (λ keys, ⌜keys = xs⌝ ∗ hold x ∗ runtime w None))%I.

  Definition names_reader_spec (read : binding Σ (option Id) (list Id)) : iProp Σ :=
    (□ ∀ names a w, ⌜names_tuple (heap w) names a⌝ -∗
      accepted_ref hold names -∗ runtime w None -∗ run read names
        (λ keys, ⌜keys = vector_keys a⌝ ∗ accepted_ref hold names ∗ runtime w None))%I.

  Definition read_names (read : binding Σ Id (list Id)) : binding Σ (option Id) (list Id).
  Proof.
    refine {| run := λ names Φ, match names with Some x => run read x Φ | None => Φ [] end |}.
    iIntros ([x|] Φ Ψ) "H Hk"; [by iApply (run_wand with "H Hk")|by iApply "Hk"].
  Defined.

  Lemma implement_names read :
    tuple_reader_spec read -∗ names_reader_spec (read_names read).
  Proof.
    iIntros "#Hread !>" ([x|] a w Hnames) "Hn Hw".
    - iApply ("Hread" $! x (vector_keys a) w with "[] Hn Hw").
      iPureIntro. by apply read_tuple_exact.
    - change (vector_keys a = []) in Hnames. by rewrite Hnames; iFrame.
  Qed.
End Names.

Section Logical.
  Context `{Countable Id, !objectsG Σ Id} {W E : Type}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ heap rest).

  Lemma logical_tuple_reader :
    ⊢ tuple_reader_spec runtime (root γ) heap (graph_read γ read_tuple).
  Proof.
    iIntros "!>" (x xs w Hread) "Hx Hw".
    iApply (run_current_read γ read_tuple heap rest _ _ _ _ _ Hread with "Hw").
    iIntros "Hw". by iFrame.
  Qed.

  Lemma logical_names_reader :
    ⊢ names_reader_spec runtime (root γ) heap (read_names (graph_read γ read_tuple)).
  Proof. iApply implement_names. iApply logical_tuple_reader. Qed.
End Logical.
