From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number HashInteger SequenceStorage
  DictWalk DictStorage IdentityTable DictStorageUpdate GraphCursor.
From SnakeEyes.Iris Require Import Contract Ownership Reference GraphHandles GraphIndicator
  DictionaryState DictExample DictStorageReference DictWalk CursorState CursorEntry GraphCursor
  CursorClient CursorCount.
From SnakeEyes.Runtime Require Import CheckGraph SetStorage.
From SnakeEyes.Iris Require Import GraphRoots DictStorage CursorExample.
Require SnakeEyes.Iris.MergeDictionary.

(* Reuse the dictionary constructed during the known-hash set examples.
   Its two live pairs have a deleted predecessor, a self-reference and
   two distinct keys. *)
Definition initial := mapping MergeDictionary.source.
Definition changed := result_world initial 11 8 (Some 11).
Definition removed := result_world changed 11 8 None.
Definition changed_cells := [None; Some (7,11); Some (8,11)].
Definition remaining_cells := [None; Some (7,11); None].

Lemma valid : allowed 11 initial 11.
Proof.
  split; first done. exists MergeDictionary.header,MergeDictionary.cells.
  split; first done. change (NoDup [7;8]). repeat constructor; set_solver.
Qed.

Lemma second_key_stable :
  successor (cursor changed (11,2%Z)) = successor (cursor initial (11,2%Z)) /\
  cursor changed (11,2%Z) = Some (3%Z,(8,11)).
Proof. split; last done. exact (cursor_replace initial 11 8 11 8 4 2 eq_refl). Qed.

Section Scenario.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_mapG Σ nat (set_entry nat),
    !ghost_varG Σ (option nat), !ghost_varG Σ (cursor_cell nat)}.
  Local Notation runtime γ η κ δ := (dictionary_runtime γ η κ δ 11 4).
  Local Notation hash := (integer_hash domain64 0).

  Lemma start :
    ⊢ |==> ∃ γ η κ δ, runtime γ η κ δ initial None ∗ root γ 11 ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod MergeDictionary.bootstrap as (γ η κ ζ δ) "(Hw & Harg & Hfree)".
    iDestruct "Hw" as "[_ Hw]". iDestruct "Hw" as (rs) "([Hs _] & He & Herr)".
    iDestruct "Harg" as "(_ & Hx & Hd)". iDestruct "Hd" as (h xs) "[_ Hd]".
    iMod (acquire_dictionary_root γ η κ initial rs 8 with "Hs") as "[Hs Hkey]".
    { by apply check_live_exact. }
    iModIntro. iExists γ,η,κ,δ. iSplitR "Hx Hkey Hfree"; last by iFrame.
    rewrite state_storage. iExists _,h,xs. by iFrame.
  Qed.

  (* The first promotion makes the receiver itself available as the new
     value for key 8. Reading that value creates a second independent root.
     The caller keeps both even after deletion removes the new edge. *)
  Lemma replace_and_promote :
    ⊢ |==> ∃ γ η κ δ pos,
      root γ 11 ∗ root γ 11 ∗ root γ 11 ∗ root γ 8 ∗ root γ 4 ∗
      number (O:=nat) pos 3 ∗ runtime γ η κ δ removed None.
  Proof.
    iMod start as (γ η κ δ) "(Hw & Hx & Hkey & Hfree)".
    iMod (new_cell (O:=nat) (inl 0%Z)) as (pos) "Hpos".
    iMod (perform_next γ η κ δ 11 4 11 pos 0 initial None MergeDictionary.cells
      eq_refl with "Hx Hw Hpos") as (first) "(Hx & Hw & -> & Hpos & Hfirst)".
    iMod (perform γ η κ δ 11 4 hash 11 8 (Some 11) initial valid
      with "Hx Hkey Hfirst Hw") as "(Hx & Hkey & Hfirst & Hw)".
    iMod (perform_next γ η κ δ 11 4 11 pos 2 changed None changed_cells
      eq_refl with "Hx Hw Hpos") as (second) "(Hx & Hw & -> & Hpos & Hsecond)".
    iMod (perform γ η κ δ 11 4 hash 11 8 None changed
      (result_valid _ _ _ 8 (Some 11) valid) with "Hx Hkey [] Hw")
      as "(Hx & Hkey & _ & Hw)"; first done.
    iModIntro. iExists γ,η,κ,δ,pos. by iFrame.
  Qed.

  (* A failed deletion installs an exception. Start a fresh traversal
     after this structural edit. The count loop and the value client can
     both run while this same exception remains pending. *)
  Lemma count_while_pending :
    ⊢ |==> ∃ γ η κ δ (n : nat) (r : option nat),
      ⌜n = 1 /\ r = Some 11⌝ ∗ root γ 11 ∗ root γ 11 ∗ root γ 11 ∗
      root γ 11 ∗ root γ 8 ∗ root γ 4 ∗ runtime γ η κ δ removed (Some 4).
  Proof.
    iMod replace_and_promote as (γ η κ δ old)
      "(Hx & Hfirst & Hsecond & Hkey & Hfree & _ & Hw)".
    have Hchanged := result_valid _ _ _ 8 (Some 11) valid.
    iMod (perform γ η κ δ 11 4 hash 11 8 None removed
      (result_valid _ _ _ 8 None Hchanged) with "Hx Hkey [] Hw")
      as "(Hx & Hkey & _ & Hw)"; first done.
    iMod (perform_count γ η κ δ 11 4 11 removed (Some 4) remaining_cells
      eq_refl with "Hx Hw") as (n Hn) "[Hx Hw]".
    iMod (new_cell (O:=nat) (inl 0%Z)) as (pos) "Hpos".
    iMod (perform_next γ η κ δ 11 4 11 pos 0 removed (Some 4) remaining_cells
      eq_refl with "Hx Hw Hpos") as (r) "(Hx & Hw & %Hr & Hpos & Hthird)".
    iMod (perform_next γ η κ δ 11 4 11 pos 2 removed (Some 4) remaining_cells
      eq_refl with "Hx Hw Hpos") as (end_value) "(Hx & Hw & -> & Hpos)".
    iModIntro. iExists γ,η,κ,δ,n,r. by iFrame.
  Qed.
End Scenario.
