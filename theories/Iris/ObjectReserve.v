From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects SequenceStorage BuilderProfile RepeatCall ObjectBuild.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Argument
  GraphHandles LengthConversion ReleaseAll ReleaseRealization Realization RealizeEffects
  CoveredLoans BuilderState PackState PackAccess.

Section Access.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Local Notation hold := (root γ).
  Local Notation packed := (packing_state policy γ η ρ empty).

  (* Retain permanent roots for None and the null-input exception.
     A freshly returned None needs its own root too. *)
  Definition state w err := (packed w err ∗ hold none ∗ hold system)%I.
  Definition drop := reindex_binding (graph_drop γ) (@Some Id).
  Definition discard := drain_binding drop.

  Lemma realize_discard : realizable discard.
  Proof. apply realize_drain, realize_reindex, realize_drop. Qed.

  Lemma state_live : ⊢ readable state hold (λ w, live (sequence_heap w)).
  Proof.
    iIntros "!>" (x w) "Hx [Hw _]".
    iPoseProof (item_live policy γ η ρ empty) as "#H".
    by iApply ("H" with "Hx Hw").
  Qed.

  Lemma return_live x w (Φ : option Id -> iProp Σ) :
    live (sequence_heap w) x -> state w None -∗
    (hold x -∗ state w None -∗ Φ (Some x)) -∗ run (graph_pin γ) (Some x) Φ.
  Proof.
    iIntros (Hx) "[Hw Hr] Hk".
    iPoseProof (packed_promote policy γ η ρ empty) as "#Hpin".
    iPoseProof ("Hpin" $! (Some x) (Some x) w None with "[] Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (v) "[Href Hw]".
    iDestruct (reference_exact γ (Some x) v with "Href") as "[-> Hx]".
    iApply ("Hk" with "Hx"). by iFrame.
  Qed.

  Lemma drop_spec : ⊢ drop_value_spec state hold no_change drop.
  Proof.
    iIntros "!>" (x err w) "Hx [[Hw Hcache] Hr]".
    iPoseProof (run_builder_drop policy γ η ρ w err (Some x) with "Hx Hw") as "H".
    iApply (run_wand (graph_drop γ) with "H"). iIntros (_) "Hw".
    iExists w. by iFrame.
  Qed.

  Lemma discard_roots xs w err :
    list_roots γ xs -∗ state w err -∗ run discard xs (λ _, state w err).
  Proof.
    iIntros "Hx Hw".
    iPoseProof (run_release_all state hold no_change drop xs err w with "[] Hx Hw") as "H";
      first iApply drop_spec.
    iApply (run_wand with "H"). iIntros (_) "H". iDestruct "H" as (after Hstep) "Hw".
    by apply deferred_release in Hstep as ->.
  Qed.
End Access.
