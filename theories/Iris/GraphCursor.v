From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictWalk DictStorage GraphCursor.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles Realization DictionaryState
  DictWalk CursorState CursorEntry.

Section Cursor.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id),
            !ghost_varG Σ (cursor_cell Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variables target exc : Id.
  Local Notation state := (dictionary_world Id).
  Local Notation runtime := (dictionary_runtime γ η κ δ target exc).
  Local Notation receive := (graph_handle γ).
  Local Notation live_at := (λ w : state, live (heap w)).
  Local Notation query := (read_dictionary γ η κ (@cursor Id _ _)).

  Definition walk := entry query.

  Lemma realize_walk : realizable walk.
  Proof. apply realize_entry, realize_read_dictionary. Qed.

  Variable model : walk_model state Id Id.
  Hypothesis physical : forall w x, positions model w x = stored_cells w x.

  Lemma select_correct :
    ⊢ select_spec query model runtime receive live_at.
  Proof.
    iIntros "!>" (p x w err xs i Hxs) "[-> Hp] Hw".
    iApply (read_current γ η κ δ target exc cursor (x,i) w err with "Hw"). iIntros "Hw".
    rewrite physical in Hxs.
    iSplit; first by iPureIntro; apply cursor_at.
    iSplitL "Hp"; first by iFrame.
    iAssert ⌜heap_closed (heap w) ∧ dict_consistent w⌝%I as %[Hclosed Hdict].
    { rewrite state_storage. iDestruct "Hw" as (rs header ys) "(((_ & Hs & _) & _ & %Hd) & _)".
      iDestruct (store_closed with "Hs") as %Hc. by iPureIntro. }
    iFrame "Hw". iPureIntro. destruct (cursor w (x,i)) as [[j [k v]]|] eqn:Hread; last done.
    exact (cursor_live _ _ _ _ _ _ Hclosed Hdict Hread).
  Qed.

  Lemma walk_correct limit :
    ⊢ walk_spec model runtime receive limit (number (O:=Id)) (output live_at) walk.
  Proof. iApply implement_cursor. iApply select_correct. Qed.
End Cursor.
