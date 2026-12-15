From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number HashInteger SequenceStorage
  DictWalk DictStorage IdentityTable DictStorageUpdate GraphCursor.
From SnakeEyes.Iris Require Import Contract Ownership Reference GraphHandles GraphIndicator
  DictionaryState DictExample DictStorageReference DictWalk CursorState CursorEntry GraphCursor
  CursorClient CursorCount.

Section Clients.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id),
            !ghost_varG Σ (cursor_cell Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variables target exc : Id.
  Local Notation state := (dictionary_world Id).
  Local Notation runtime := (dictionary_runtime γ η κ δ target exc).
  Local Notation receive := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation live_at := (λ w : state, live (heap w)).
  Local Notation next := (walk γ η κ).
  Local Notation num := (number (O:=Id)).
  Local Notation retain := (graph_pin γ).
  (* Neither cursor client consults error objects or string flags. *)
  Local Notation model := (readings (λ _ : Id, false) exc exc).

  Lemma perform_next x pos i w err xs :
    stored_cells w x = Some xs ->
    hold x -∗ runtime w err -∗ num pos i ==∗
    ∃ r : option Id, hold x ∗ runtime w err ∗
    match dict_next xs i with
    | None => ⌜r = None⌝ ∗ num pos i
    | Some (j,(_,v)) => ⌜r = Some v⌝ ∗ num pos j ∗ hold v
    end.
  Proof.
    iIntros (Hx) "Hx Hw Hi".
    iMod (new_cell (O:=Id) (inr None)) as (tmp) "Htmp".
    iPoseProof (run_next_value next retain model runtime receive receive live_at
      (Z.of_nat (length xs)) x pos tmp None x w err xs i Hx ltac:(done)
      with "[] [] [Hx] Hw Hi Htmp") as "H".
    { iApply (walk_correct γ η κ δ target exc model (λ _ _, eq_refl)). }
    { iApply promote_correct. }
    { by iFrame. }
    iMod (realize_next_value next retain (realize_walk γ η κ) (realize_pin γ)
      (x,pos,tmp) _ with "H") as (r) "([_ Hx] & Hw & H)".
    iModIntro. iExists r. iFrame.
    destruct (dict_next xs i) as [[j [key v]]|].
    - iDestruct "H" as "(Hj & _ & Hr)".
      iDestruct (reference_exact with "Hr") as "[-> Hv]". by iFrame.
    - iDestruct "H" as "(Hi & _ & ->)". by iFrame.
  Qed.

  Lemma perform_count x w err xs :
    stored_cells w x = Some xs ->
    hold x -∗ runtime w err ==∗
    ∃ n : nat, ⌜n = length (live_entries xs)⌝ ∗ hold x ∗ runtime w err.
  Proof.
    iIntros (Hx) "Hx Hw".
    iMod (new_cell (O:=Id) (inl 0%Z)) as (pos) "Hi".
    iPoseProof (run_count next model runtime receive live_at (Z.of_nat (length xs))
      x w err xs Hx ltac:(done) (S (length xs)) x pos ltac:(lia)
      with "[] [Hx] Hw Hi") as "H".
    { iApply (walk_correct γ η κ δ target exc model (λ _ _, eq_refl)). }
    { by iFrame. }
    iMod (realize_count next (S (length xs)) (realize_walk γ η κ) (x,pos,0) _
      with "H") as (n Hn) "([_ Hx] & Hw & _)". iModIntro. iExists n. by iFrame.
  Qed.
End Clients.
