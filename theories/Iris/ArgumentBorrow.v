From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing Text Indexed TupleView
  ParseArgs ObjectFormat GraphArguments ArgumentChoice ArgumentExample.
From SnakeEyes.Iris Require Import Contract Ownership Reference GraphRoots Collection
  Tracing GraphBootstrap GraphHandles CountedGraph CursorState GraphArguments ArgumentCursor.

Local Notation address := (option gname).
Definition pair := Pattern 2 0 0.

Section Pair.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id),
    !ghost_varG Σ (cursor_cell Id), !ghost_varG Σ (cursor_cell (list address))}.
  Variable γ : object_names.
  Variable η : gname.
  Variable sys kind_error : Id.
  Local Notation current := (counted γ η sys kind_error).

  (* Two occurrences of the same element can be written to two
     distinct destinations. Neither write changes the root multiset.
     The active cursor can be inspected again at the same position. *)
  Theorem run_aliases t x h rs bytes c p q (old prev : option Id) :
    matches pair bytes -> read_tuple h t = Some [x;x] ->
    root γ t -∗ active c [p;q] -∗ handle p old -∗ handle q prev -∗ current h rs None -∗
    run (entry γ η sys kind_error) (Some t,bytes,c,[p;q]) (λ r,
      run snapshot c (λ tail, ⌜r = accepted [x;x] ∧ tail = [p;q] ∧ p ≠ q ∧ live h x⌝ ∗
        root γ t ∗ active c [p;q] ∗ handle p (Some x) ∗ handle q (Some x) ∗ current h rs None))%I.
  Proof.
    iIntros (Hformat Ht) "Ht Hc Hp Hq Hw".
    iDestruct (separate with "Hp Hq") as %Hneq.
    iAssert (⌜heap_closed h⌝)%I as %Hclosed.
    { iDestruct "Hw" as "[Hg _]". by iApply (store_closed with "Hg"). }
    have Hlive := tuple_live _ _ _ Hclosed Ht.
    have Hfirst : live h x by inversion Hlive.
    have Hread : inspect sys kind_error h (Format TupleInput (Some t) bytes) =
      Some (accepted [x;x]).
    { rewrite /inspect (read_matches pair bytes Hformat eq_refl) /= /unpack.
      change (contents _ _ h t) with (read_tuple h t). by rewrite Ht. }
    have Hfit : fits sys kind_error h (length [p;q]) (accepted [x;x]).
    { apply (accepted_fits sys kind_error h 2 [x;x] ltac:(done) Hlive). }
    iApply (read_at _ c [p;q] _ with "Hc"). iIntros "Hc".
    iPoseProof (run_counted γ η sys kind_error h rs _ [p;q] [old;prev] _
      Hread Hfit with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand with "H"). iIntros (r) "(-> & Hslots & Hw)".
    iDestruct "Hslots" as "(Hp & Hq & _)".
    iApply (read_at _ c [p;q] _ with "Hc"). iIntros "Hc". by iFrame.
  Qed.
End Pair.

Section Collection.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat), !ghost_varG Σ (cursor_cell nat),
    !ghost_varG Σ (cursor_cell (list address))}.
  Local Notation start := (ArgumentExample.snapshot Repeated).
  Local Notation result := (sweep start reserved).
  Local Notation stale :=
    (current_borrow (@eq (option nat)) live (λ _ x, x) result (Some value) (Some value)).

  (* Both output words survive collection, but neither is a valid
     borrow of the retired element. *)
  Theorem borrowed_then_dropped :
    ⊢ |==> ∃ γ η c p q,
      tracing_state γ result reserved ∗ error_slot γ η None ∗ root γ system ∗ root γ typ ∗
      active c [p;q] ∗ handle p (Some value) ∗ handle q (Some value) ∗
      retired γ target ∗ retired γ value ∗ ⌜p ≠ q ∧ ¬stale⌝.
  Proof.
    iMod (bootstrap_graph start initial_roots (closed Repeated) (ready Repeated))
      as (γ) "([Hs Hfacts] & _ & Hroots)".
    iEval (rewrite /initial_roots /reserved !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[Hsys Hty] Ht]".
    iMod (ghost_var_alloc (None : option nat)) as (η) "Hempty".
    iMod (new_cell (inr (None : option nat))) as (p) "Hp".
    iMod (new_cell (inr (Some target))) as (q) "Hq".
    iMod (new_cell (inr (Some [p;q]))) as (c) "Hc".
    iPoseProof (run_aliases γ η system typ target value start initial_roots (format pair)
      c p q None (Some target) with "Ht Hc Hp Hq [Hs Hsys Hty Hempty]") as "H";
      [by left | done | by iFrame |].
    iMod (entry_real γ η system typ _ _ with "H") as (r) "H".
    iMod (CursorState.realize_read _ c _ with "H") as (tail)
      "(%H & Ht & Hc & Hp & Hq & Hw)".
    destruct H as (_ & _ & Hneq & _).
    iPoseProof (counted_drop γ η id (reserve γ system typ) start reserved None target
      (λ _, counted γ η system typ start reserved None) with "Ht Hw []") as "H";
      first by iIntros "$".
    iMod (realize_drop γ (Some target) _ with "H") as (_) "(Hs & He & Hsys & Hty)".
    iMod (trace_sweep γ start reserved with "[Hs Hfacts]") as "(Hs & #Hd & _)"; first by iFrame.
    have Howner : candidates start reserved !! target = Some (receiver Repeated) by vm_compute.
    have Hvalue : candidates start reserved !! value = Some (record 0 Ordinary) by vm_compute.
    iAssert (⌜¬stale⌝)%I as %Hstale.
    { iDestruct "Hs" as "[Hs _]".
      by iApply (retired_borrow_invalid _ _ γ result reserved _ value _ _ Hvalue with "Hs Hd"). }
    iModIntro. iExists γ,η,c,p,q. iFrame. iSplit.
    - by iApply (retired_member _ _ _ _ Howner with "Hd").
    - iSplit; first by iApply (retired_member _ _ _ _ Hvalue with "Hd"). done.
  Qed.
End Collection.
