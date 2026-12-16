From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects SequenceStorage BuilderProfile
  TupleView BuildValue BuildFormat ObjectBuild ParseArgs ArgumentChoice BuildParse.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList ArgumentList Methods
  GraphHandles GraphIndicator CountedGraph CursorState GraphArguments ArgumentHold
  ObjectReserve ObjectExecution BuildParse.

Section Execution.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id), !ghost_varG Σ (cursor_cell Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.
  Local Notation state := (shared policy γ η ρ empty none system typ).
  Local Notation heap := sequence_heap.
  Local Notation roots := (list_roots γ).
  Local Notation build := (prediction policy empty none).
  Local Notation profile := (model policy empty none system).
  Local Notation publish := (success_refs (root γ)).
  Variable allow : bool.
  Local Notation selected := (answer system typ allow).

  Lemma cache_view w err :
    state w err -∗ ⌜read_tuple (heap w) empty = Some []⌝.
  Proof.
    iIntros "[[[Hw [_ [Hd _]]] _] _]".
    iDestruct "Hw" as (rs) "((_ & Hs & _) & _)".
    iDestruct (object_lookup with "Hs Hd") as %Hd.
    iPureIntro. by rewrite /read_tuple Hd.
  Qed.

  (* The cell is internal to the client. Its old word has no associated
     live reference. On an optional parse it is initialized before any
     conversion. Only a successful parse may load it. *)
  Lemma parse_and_release w t u p old :
    matches (shape allow) u ->
    let r := selected t (heap w) in
    root γ t -∗ handle p old -∗ state w None ==∗
      handle p (result_word system typ allow t (heap w) old) ∗
      state w (pending r) ∗ publish r.
  Proof.
    iIntros (Hu r) "Ht Hp Hw".
    iEval (rewrite parser_view) in "Hw". iDestruct "Hw" as "[Hw Hrest]".
    iDestruct (open_count γ ρ system typ (heap w) with "Hw") as (rs) "Hw".
    iPoseProof (run_hold γ ρ system typ allow t u p old (heap w) rs Hu
      with "Ht Hp Hw") as "H".
    iMod (hold_real γ ρ system typ allow (t,u,p) _ with "H") as (v) "[Ht H]".
    iDestruct "H" as "(-> & Hp & Hx & Hw)".
    iDestruct (hide_count γ ρ id (reserve γ system typ) (heap w) _ _ with "Hw") as "Hw".
    iAssert (state w (pending r)) with "[Hw Hrest]" as "Hw".
    { rewrite parser_view. by iFrame. }
    iPoseProof (release_temporary policy γ η ρ empty none system typ t w (pending r)
      with "Ht Hw") as "H".
    iMod (realize_drop γ (Some t) _ with "H") as (_) "Hw".
    iModIntro. iFrame "Hp Hw". unfold r. by destruct (selected t (heap w)).
  Qed.

  Definition local_after how args w old :=
    match (build how args w).1 with
    | Raised _ => old
    | Returned t => result_word system typ allow t (heap (build how args w).2) old
    end.

  (* Run both format decoders and the graph updates. A failed build
     leaves even the optional client's initialization unexecuted. *)
  Theorem execute how args loans w s u p old :
    accepts how args.*1 s -> covers loans (inputs Retain args) ->
    matches (shape allow) u ->
    let mid := build how args w in
    let out := outcome policy empty none system typ allow how args w in
    roots loans -∗ roots (inputs Transfer args) -∗ handle p old -∗ state w None ==∗
      ⌜BuildValue.build profile how args w mid.1 mid.2⌝ ∗
      ⌜roundtrip policy empty none system typ allow how args w out mid.2⌝ ∗
      roots loans ∗ handle p (local_after how args w old) ∗
      state mid.2 (pending out) ∗ publish out.
  Proof.
    iIntros (Hs Hcover Hu mid out) "Hl Hm Hp [Hw Htyp]".
    iMod (object_execution policy γ η ρ empty none system s how args loans w Hs Hcover
      with "Hl Hm Hw") as "(%Hbuild & Hl & Hw & Href)".
    have Hstep : roundtrip policy empty none system typ allow how args w out mid.2.
    { by apply roundtrip_exact. }
    iFrame "Hl". iFrame (Hbuild Hstep).
    unfold out, mid, outcome, local_after.
    destruct (build how args w) as [[t|e] after].
    - iApply (parse_and_release after t u p old Hu with "Href Hp [Hw Htyp]"). by iSplitL "Hw".
    - iModIntro. iSplitL "Hp"; first done. iSplitL "Hw Htyp"; last done. by iSplitL "Hw".
  Qed.
End Execution.
