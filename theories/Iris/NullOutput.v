From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects MapResult Text ParseArgs
  ObjectFormat ArgumentSlots GraphArguments RequiredObject FirstSlot NullOutput.
From SnakeEyes.Iris Require Import Contract Ownership Methods GraphHandles CountedGraph
  CursorState ArgumentSlots GraphArguments RequiredHandle.

Section Absent.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id),
    !ghost_varG Σ (cursor_cell Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Local Notation state := (counted γ ρ system typ).
  Local Notation client := (keep_first γ ρ system typ).
  Local Notation words := (cells (handle (O:=Id))).

  (* On omission the client still reads the cell and calls the
     nullable pin operation. The latter preserves the base multiset. *)
  Lemma run_missing p h rs t bytes d ps tail :
    valid TupleInput p bytes (Some t) -> length (d :: ps) = arity p -> omitted p h t ->
    root γ t -∗ words (d :: ps) (None :: tail) -∗ state h (rs ⊎ {[+ t +]}) None -∗
    run client (t,bytes,d,ps) (λ y,
      ⌜y = None⌝ ∗ words (d :: ps) (None :: tail) ∗ state h rs None)%I.
  Proof.
    iIntros (Hvalid Hlen Ho) "Ht Hslots Hw".
    have Hread : inspect system typ h (Format TupleInput (Some t) bytes) = Some (accepted []).
    { destruct Hvalid as (Hm & Hkw & _).
      rewrite /inspect (read_matches p bytes Hm Hkw) -(proj1 (omission system typ _ _ _) Ho).
      done. }
    iPoseProof (run_counted γ ρ system typ h (rs ⊎ {[+ t +]}) _ (d :: ps) (None :: tail)
      (accepted []) Hread ltac:(split; [apply Nat.le_0_l|constructor]) with "Hslots Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "(-> & [Hd Htail] & Hw)".
    iApply (read_at (@inr Z (option Id)) _ _ _ with "Hd"). iIntros "Hd".
    iApply (counted_drop γ ρ id (reserve γ system typ) h rs None t _ with "Ht Hw").
    iIntros "Hw". by iFrame.
  Qed.

  Theorem run_nullable p h rs t bytes d ps old tail :
    valid TupleInput p bytes (Some t) -> length (d :: ps) = arity p ->
    (omitted p h t -> old = None) ->
    let r := receipt system typ p h t in
    let out := null_result system typ p h t in
    root γ t -∗ words (d :: ps) (old :: tail) -∗ state h (rs ⊎ {[+ t +]}) None -∗
    run client (t,bytes,d,ps) (λ y,
      graph_reference γ (encode_result id None out).1 y ∗
      words (d :: ps) (patch Some (old :: tail) (writes r)) ∗
      state h (with_return id rs out) (pending out))%I.
  Proof.
    iIntros (Hp Hlen Hready r out) "Ht Hd Hw".
    destruct (base.decide (omitted p h t)) as [Ho|Hg].
    - unfold r, out. rewrite (Hready Ho) (null_omitted _ _ _ _ _ Ho)
        (proj1 (omission system typ _ _ _) Ho).
      by iApply (run_missing p h rs t bytes d ps tail Hp Hlen Ho with "Ht Hd Hw").
    - iPoseProof (run_slot γ ρ system typ p h rs t bytes d ps old tail t Hp
        (ignore_previous _ _ _ _ _ _ Hg) Hlen with "Ht Hd Hw") as "H".
      iApply (run_wand with "H"). iIntros (y) "(-> & Hd & Hx & Hw)".
      unfold out. rewrite (null_supplied _ _ _ _ _ Hg) reference_exact.
      change (chosen system typ p h t t) with (head_result system typ p h t).
      destruct (head_result system typ p h t); by iFrame.
  Qed.
End Absent.
