From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result OnError Indexed SequenceStorage
  GraphCollection GraphCollectionAPI RootDrain SequenceSplice.
From SnakeEyes.Iris Require Import Contract Ownership RootList ReleaseAll Realization
  GraphList GraphListRelease.
Require SnakeEyes.Iris.ReleaseRealization.

Section Drain.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation refs := (list_roots γ).
  Variable R : gmultiset Id -> Id -> state -> state -> Prop.
  Variable drop : binding Σ Id unit.
  Local Notation policy := (drops cfg γ η δ ζ R drop).
  Local Notation drain := (drain_binding drop).
  Implicit Types (w : state) (rs : gmultiset Id) (xs : list Id).

  Lemma realize_drops : realizable drop -> realizable drain.
  Proof. apply ReleaseRealization.realize_drain. Qed.

  Lemma run_drain w rs xs :
    policy -∗ store w (pinned rs xs) None -∗ refs xs -∗
    run drain xs (λ _, ∃ after,
      ⌜release_all (λ x (_ : option Id), release_item table x) xs None w after /\
        RootDrain.drops R rs xs w after⌝ ∗ store after rs None)%I.
  Proof.
    revert w. induction xs as [|x xs IH]; iIntros (w) "#Hdrop Hw Hrefs".
    - rewrite pin_empty. iExists w. iSplit; last done. by iPureIntro; split.
    - rewrite pin_cons list_roots_cons. iDestruct "Hrefs" as "[Hx Hrefs]".
      iApply (run_wand drop with "(Hdrop Hw Hx)"). iIntros (_) "H".
      iDestruct "H" as (mid [Hrelease Hstep]) "Hw".
      iPoseProof (IH mid with "Hdrop Hw Hrefs") as "H".
      iApply (run_wand drain with "H"). iIntros (_) "H".
      iDestruct "H" as (after [Hrest Htail]) "Hw".
      iExists after. iFrame. iPureIntro. split; by exists mid.
  Qed.

  Lemma run_stack w rs xs :
    policy -∗ store w (pinned rs (rev xs)) None -∗ refs (rev xs) -∗
    run drain (rev xs) (λ _, ∃ after,
      ⌜release_stack table xs w after /\ RootDrain.drops R rs (rev xs) w after⌝ ∗
      store after rs None)%I.
  Proof. iApply run_drain. Qed.
End Drain.
