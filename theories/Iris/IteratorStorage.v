From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Mutation SequenceStorage
  Protocol Iteration IteratorObjects IteratorStorage.
From SnakeEyes.Iris Require Import Ownership Allocation SequenceStorage Contract Reference Iteration.

Definition iteratorsΣ (Id : Type) `{Countable Id} : gFunctors :=
  #[sequencesΣ Id; ghost_mapΣ Id (cursor_entry Id)].

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (cursor_entry Id)}.
  Implicit Types (γ : object_names) (η κ : gname) (w : iterator_world Id)
    (roots : gmultiset Id) (it x cls : Id) (position : cursor Id).

  Definition iterator_store γ η κ w roots : iProp Σ :=
    (sequence_store γ η (sequence_data w) roots ∗
      ghost_map_auth κ 1 (cursors w) ∗ ⌜cursor_consistent w⌝)%I.

  Definition active_cursor γ κ it cls position : iProp Σ :=
    (⌜position ≠ Exhausted⌝ ∗ object_fact γ it 1 (cursor_record cls position) ∗
      it ↪[κ] ((cls, position) : cursor_entry Id))%I.

  (* Freezing the table entry is sound because the terminal state has no
     successor other than itself. It keeps no object or source root. *)
  Definition terminal_cursor κ it cls : iProp Σ :=
    (it ↪[κ]□ ((cls, Exhausted) : cursor_entry Id))%I.

  Global Instance terminal_persistent κ it cls : Persistent (terminal_cursor κ it cls).
  Proof. unfold terminal_cursor. apply _. Qed.

  Lemma new_iterator_store γ η sw roots :
    sequence_store γ η sw roots ==∗ ∃ κ, iterator_store γ η κ (IteratorWorld sw ∅) roots.
  Proof.
    iIntros "Hs". iMod (ghost_map_alloc_empty (K := Id) (V := cursor_entry Id)) as (κ) "Hm".
    iModIntro. iExists κ. rewrite /iterator_store /=. iFrame.
    iPureIntro. intros it cls pos. simpl. by rewrite lookup_empty.
  Qed.

  Lemma active_position γ η κ w roots it cls position :
    iterator_store γ η κ w roots -∗ active_cursor γ κ it cls position -∗
    ⌜cursors w !! it = Some (cls, position)⌝.
  Proof.
    iIntros "(_ & Hm & _) (_ & _ & Hit)". iApply (ghost_map_lookup with "Hm Hit").
  Qed.

  Lemma active_live γ η κ w roots it cls position :
    iterator_store γ η κ w roots -∗ active_cursor γ κ it cls position -∗
    ⌜live (iterator_heap w) it⌝.
  Proof.
    iIntros "[(_ & Hs & _) _] (_ & Hit & _)".
    iDestruct (object_lookup with "Hs Hit") as %Hit. iPureIntro. by eexists.
  Qed.

  Lemma active_sources_live γ η κ w roots it cls position :
    iterator_store γ η κ w roots -∗ active_cursor γ κ it cls position -∗
    ⌜items_live (sequence_data w) (cursor_sources position)⌝.
  Proof.
    iIntros "[(_ & Hs & _) _] (_ & Hit & _)".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (object_lookup with "Hs Hit") as %Hit.
    iPureIntro. eapply cursor_edges_live; eassumption.
  Qed.

  Lemma terminal_position γ η κ w roots it cls :
    live (iterator_heap w) it -> iterator_store γ η κ w roots -∗ terminal_cursor κ it cls -∗
    ⌜position_at w it = Some Exhausted ∧ supports CheckIterator (iterator_features w it) = true⌝.
  Proof.
    iIntros (Hlive) "(_ & Hm & _) Hdone".
    iDestruct (ghost_map_lookup with "Hm Hdone") as %Hit.
    iPureIntro. have Hpos := position_visible _ _ _ _ Hlive Hit.
    split; first done. simpl. apply bool_decide_true. by eexists.
  Qed.

  Lemma terminal_not_active γ κ it cls other position :
    terminal_cursor κ it cls -∗ active_cursor γ κ it other position -∗ False.
  Proof.
    iIntros "Hdone (_ & _ & Hit)".
    iDestruct (ghost_map_elem_ne with "Hit Hdone") as %Hne. done.
  Qed.

  Lemma source_position γ η κ w roots x q header family items :
    iterator_store γ η κ w roots -∗ published γ η x q header family items -∗
    ⌜current_items w x = Some items ∧ cursors w !! x = None⌝.
  Proof.
    iIntros "(Hs & _ & %Hcur) Hseq".
    iDestruct (payload_lookup with "Hs Hseq") as %Hrow.
    iPureIntro. rewrite /current_items Hrow. split; first done.
    destruct (cursors w !! x) as [[c pos]|] eqn:Hx; last done.
    have Hbad := proj1 (Hcur _ _ _ Hx). rewrite Hbad in Hrow. discriminate.
  Qed.

  Lemma source_update_frame γ η κ w roots x header phase :
    cursors w !! x = None ->
    iterator_store γ η κ w roots -∗ sequence_store γ η (sequence_data w) roots ∗
    (∀ rs, sequence_store γ η (put_payload (sequence_data w) x header phase) rs -∗
      iterator_store γ η κ (change_source w x header phase) rs).
  Proof.
    iIntros (Hfree) "($ & Hm & %Hcur)". iIntros (rs) "Hs".
    rewrite /iterator_store /=. iFrame. iPureIntro. by apply change_source_consistent.
  Qed.

  Lemma cursor_append {E} (effects : sequence_effects Id E) γ η κ w roots x header items value :
    let after := change_source w x header (Published ListPayload (items ++ [value])) in
    iterator_store γ η κ w roots -∗ published γ η x 1 header ListPayload items -∗
    root γ value ==∗ iterator_store γ η κ after roots ∗
    published γ η x 1 header ListPayload (items ++ [value]) ∗ root γ value ∗
    ⌜append_call (storage_arrays effects) x items (sequence_data w) value
      (Returned tt) (sequence_data after)⌝.
  Proof.
    iIntros (after) "Hs Hseq Hv".
    iDestruct (source_position with "Hs Hseq") as %[_ Hfree].
    iDestruct (source_update_frame _ _ _ _ _ _ header (Published ListPayload (items ++ [value]))
      Hfree with "Hs") as "[Hs Hclose]".
    iMod (append_list effects with "Hs Hseq Hv") as "(Hs & $ & $ & $)".
    iModIntro. iApply ("Hclose" with "Hs").
  Qed.

  Lemma capture_sources γ η κ w roots (sources : list Id) :
    items_live (sequence_data w) sources -> iterator_store γ η κ w roots ==∗
    ∃ rs, iterator_store γ η κ w rs ∗ ([∗ list] x ∈ sources, root γ x).
  Proof.
    revert roots. induction sources as [|x tail IH]; intros roots; iIntros (Hlive) "Hs".
    - iModIntro. iExists roots. by iFrame.
    - iDestruct "Hs" as "[Hs Hrest]".
      iMod (root_from_sequence _ _ _ _ x with "Hs") as "[Hs Hx]".
      { apply Hlive. by left. }
      iMod (IH with "[Hs Hrest]") as (rs) "[Hs Hrest]".
      { intros y Hy. apply Hlive. by right. }
      { by iFrame. }
      iModIntro. iExists rs. by iFrame.
  Qed.

  (* Give every displaced edge its own temporary root before removing
     those edges and making exhaustion permanent. *)
  Lemma detach_sources γ η κ w roots it cls position :
    let detached := install_cursor w it cls Exhausted in
    iterator_store γ η κ w roots -∗ active_cursor γ κ it cls position ==∗
    ∃ rs, iterator_store γ η κ detached rs ∗ terminal_cursor κ it cls ∗
      object_fact γ it 1 (cursor_record cls Exhausted) ∗
      ([∗ list] x ∈ cursor_sources position, root γ x).
  Proof.
    iIntros (detached) "Hs Hit".
    iDestruct (active_sources_live with "Hs Hit") as %Hlive.
    iMod (capture_sources _ _ _ _ _ _ Hlive with "Hs") as (rs) "[Hs Hrefs]".
    iDestruct "Hs" as "((%Hseq & Hs & Hpayloads) & Hm & %Hcur)".
    iDestruct "Hit" as "(%Hactive & Hit & Hpos)".
    iDestruct (ghost_map_lookup with "Hm Hpos") as %Hrow.
    destruct (Hcur _ _ _ Hrow) as [Hfree [Hobj|[Hbad _]]]; last done.
    iDestruct "Hs" as "(%Hclosed & %Hroots & Hmap & Hauth)".
    iMod (ghost_map_update (cls, Exhausted) with "Hm Hpos") as "[Hm Hpos]".
    iMod (ghost_map_elem_persist with "Hpos") as "#Hterminal".
    iMod (ghost_map_update (Some (cursor_record cls Exhausted)) with "Hmap Hit") as "[Hmap Hit]".
    iModIntro. iExists rs. iFrame "Hit Hrefs Hterminal".
    rewrite /iterator_store /sequence_store /object_store /=. iFrame.
    iPureIntro. split; last by apply install_consistent.
    split; first by apply install_preserves_payloads. split.
    - exact (detach_closed _ _ _ _ Hclosed Hobj).
    - intros y Hy. by apply live_insert, Hroots.
  Qed.

  Lemma retire_terminal γ η κ w roots it cls :
    it ∉ roots -> no_incoming (iterator_heap w) it ->
    iterator_store γ η κ w roots -∗ terminal_cursor κ it cls -∗
    object_fact γ it 1 (cursor_record cls Exhausted) ==∗
    iterator_store γ η κ (retire_iterator w it) roots ∗ retired γ it ∗
    ⌜position_at (retire_iterator w it) it = None⌝.
  Proof.
    iIntros (Hfree Hedges) "((%Hseq & Hs & Hpayloads) & Hm & %Hcur) #Hdone Hit".
    iDestruct (ghost_map_lookup with "Hm Hdone") as %Hrow.
    have Hnone := proj1 (Hcur _ _ _ Hrow).
    iMod (object_retire _ _ _ _ _ Hfree Hedges with "Hs Hit") as "[Hs $]".
    iModIntro. iSplit; last by iPureIntro; apply retired_invisible.
    rewrite /iterator_store /sequence_store. iFrame.
    iPureIntro. split; first by apply retirement_preserves_payloads.
    eapply retired_consistent; eassumption.
  Qed.

  Context {E : Type}.
  Variable hooks : iterator_hooks Id E.
  Local Notation model := (stored_iterators hooks).

  Lemma create_cursor γ η κ w roots src it :
    let pos := initial_cursor src in
    let cls := cursor_class hooks pos in
    let after := install_cursor w it cls pos in
    (match src with ByIndex x => is_Some (current_items w x) | ByCall _ _ => True end) ->
    iterator_heap w !! it = None -> is_class (iterator_heap w) cls ->
    items_live (sequence_data w) (cursor_sources pos) ->
    iterator_store γ η κ w roots ==∗
    iterator_store γ η κ after (roots ⊎ {[+ it +]}) ∗ active_cursor γ κ it cls pos ∗
    root γ it ∗ ⌜create_iterator model src w (Returned it) after⌝.
  Proof.
    iIntros (pos c after Hsrc Hfresh Hclass Hlive) "((%Hseq & Hs & Hpayloads) & Hm & %Hcur)".
    have Hfree : payloads (sequence_data w) !! it = None.
    { destruct (payloads (sequence_data w) !! it) as [[hdr phase]|] eqn:Hit; last done.
      have Hbad := Hseq _ _ _ Hit. rewrite /object_at -/(iterator_heap w) Hfresh in Hbad.
      discriminate. }
    have Habsent : cursors w !! it = None.
    { destruct (cursors w !! it) as [[cls position]|] eqn:Hit; last done.
      have Hbad := proj2 (Hcur _ _ _ Hit). rewrite /object_at Hfresh in Hbad. naive_solver. }
    iMod (ghost_map_insert it (c, pos) with "Hm") as "[Hm Hpos]"; first done.
    iMod (object_allocate _ _ _ it (cursor_record c pos) Hfresh with "Hs") as "[Hs Hit]".
    { eapply record_valid_mono; [apply live_insert|by intros y; apply fresh_class_preserved|].
      by apply (cursor_record_valid w). }
    iMod (root_acquire _ _ _ it with "Hs") as "[Hs Hr]".
    { exists (cursor_record c pos). by rewrite /object_at lookup_insert_eq. }
    iModIntro. iSplitL "Hs Hpayloads Hm".
    - rewrite /iterator_store /sequence_store. iFrame. iPureIntro.
      split; [by apply install_preserves_payloads|by apply install_consistent].
    - rewrite /active_cursor. iFrame. iPureIntro. split.
      + by destruct src.
      + by apply create_stored.
  Qed.

  Variable max : Z.

  Lemma yield_at γ η κ w roots it cls x n q header family items value :
    (0 <= n < max)%Z -> at_index items n = Some value ->
    let after := next_position w it cls x n in
    iterator_store γ η κ w roots -∗ active_cursor γ κ it cls (AtIndex x n) -∗
    published γ η x q header family items ==∗
    iterator_store γ η κ after (roots ⊎ {[+ value +]}) ∗
    active_cursor γ κ it cls (AtIndex x (n+1)) ∗
    published γ η x q header family items ∗ root γ value ∗
    ⌜observed_next hooks max it w (Some value) None after⌝.
  Proof.
    iIntros (Hn Hvalue after) "Hs Hit Hseq".
    iDestruct (active_position with "Hs Hit") as %Hpos.
    iDestruct (active_live with "Hs Hit") as %HitLive.
    iDestruct (source_position with "Hs Hseq") as %[Hitems _].
    iDestruct "Hs" as "(Hs & Hm & %Hcur)".
    iDestruct (published_live with "Hs Hseq") as %Hlive.
    iMod (root_from_sequence _ _ _ _ value (Hlive _ (index_member _ _ _ Hvalue)) with "Hs")
      as "[Hs Hv]".
    iDestruct "Hit" as "(_ & Hit & Hpos)".
    iMod (ghost_map_update (cls, AtIndex x (n+1)) with "Hm Hpos") as "[Hm Hpos]".
    iModIntro. rewrite /iterator_store /active_cursor /after /=. iFrame.
    iPureIntro. split; first by apply move_consistent. split; first done.
    apply NextReturn. by apply (stored_yield hooks max _ _ _ _ _ _ _ _ _ HitLive Hpos Hn Hitems Hvalue).
  Qed.

  Lemma release_detached γ η κ w roots it cls position (post : iterator_world Id -> iProp Σ) :
    let detached := install_cursor w it cls Exhausted in
    iterator_store γ η κ w roots -∗ active_cursor γ κ it cls position -∗
    (∀ rs, terminal_cursor κ it cls -∗ iterator_store γ η κ detached rs -∗
       ([∗ list] x ∈ cursor_sources position, root γ x) ==∗
       ∃ after final, iterator_store γ η κ after final ∗ post after ∗
        ⌜release_sources hooks (cursor_sources position) detached after⌝) ==∗
    ∃ after final, iterator_store γ η κ after final ∗ terminal_cursor κ it cls ∗
      object_fact γ it 1 (cursor_record cls Exhausted) ∗ post after ∗
      ⌜finish model (stored_effects hooks) it w after⌝.
  Proof.
    iIntros (detached) "Hs Hit Hdrop".
    iDestruct (active_position with "Hs Hit") as %Hpos.
    iMod (detach_sources with "Hs Hit") as (rs) "(Hs & #Hdone & Hd & Hrefs)".
    iMod ("Hdrop" with "Hdone Hs Hrefs") as (after final) "(Hs & Hpost & %Hdrop)".
    iAssert ⌜live (iterator_heap after) it⌝%I as %Hlive.
    { iDestruct "Hs" as "[(_ & Hs & _) _]".
      iDestruct (object_lookup with "Hs Hd") as %Hd. iPureIntro. by eexists. }
    iDestruct (terminal_position _ _ _ _ _ _ _ Hlive with "Hs Hdone") as %[Hterminal _].
    iModIntro. iExists after, final. iFrame "Hs Hdone Hd Hpost".
    iPureIntro. split; last done. by exists cls, position.
  Qed.

  (* This path has stable construction and dismissal of the bounds
     error. Dropping the displaced source is free to reenter. *)
  Lemma finish_index γ η κ w roots it cls x n items e (post : iterator_world Id -> iProp Σ) :
    (0 <= n < max)%Z -> current_items w x = Some items -> at_index items n = None ->
    past_end hooks x n w e w -> is_range_error hooks e = true -> clear_error hooks e w w ->
    let detached := install_cursor w it cls Exhausted in
    iterator_store γ η κ w roots -∗ active_cursor γ κ it cls (AtIndex x n) -∗
    (∀ rs, terminal_cursor κ it cls -∗ iterator_store γ η κ detached rs -∗ root γ x ==∗
      ∃ after final, iterator_store γ η κ after final ∗ post after ∗
        ⌜release_sources hooks [x] detached after⌝) ==∗
    ∃ after final, iterator_store γ η κ after final ∗ terminal_cursor κ it cls ∗
      object_fact γ it 1 (cursor_record cls Exhausted) ∗ post after ∗
      ⌜observed_next hooks max it w None None after⌝.
  Proof.
    iIntros (Hn Hitems Hnone Herr Hrange Hdismiss detached) "Hs Hit Hdrop".
    iDestruct (active_position with "Hs Hit") as %Hpos.
    iDestruct (active_live with "Hs Hit") as %Hlive.
    iMod (release_detached _ _ _ _ _ _ _ _ post with "Hs Hit [Hdrop]") as
      (after final) "(Hs & Hdone & Hd & Hpost & %Hfinish)".
    { iIntros (rs) "Hdone Hs [Hx _]". iApply ("Hdrop" with "Hdone Hs Hx"). }
    iModIntro. iExists after, final. iFrame. iPureIntro.
    destruct Hfinish as [(c & current & Hrow & Hrelease) Hterminal].
    eapply past_end_stop; eassumption.
  Qed.

  (* Keep the caller's iterator root across a callback that recursively
     exhausts it. The returned temporary is dropped without comparing it
     to a sentinel that the recursive call may already have destroyed. *)
  Lemma reentrant_call γ η κ w roots it cls fn sentinel :
    iterator_store γ η κ w roots -∗ active_cursor γ κ it cls (Until fn sentinel) -∗
    root γ it -∗
    (iterator_store γ η κ w roots -∗ active_cursor γ κ it cls (Until fn sentinel) ==∗
      ∃ value mid rs, iterator_store γ η κ mid rs ∗ terminal_cursor κ it cls ∗
        root γ value ∗ ⌜call_source hooks fn w (Returned value) mid⌝) -∗
    (∀ value mid rs, ⌜call_source hooks fn w (Returned value) mid⌝ -∗
      terminal_cursor κ it cls -∗ iterator_store γ η κ mid rs -∗ root γ value ==∗
      ∃ after final, iterator_store γ η κ after final ∗
        ⌜release_value hooks value None mid after⌝) ==∗
    ∃ after final, iterator_store γ η κ after final ∗ root γ it ∗ terminal_cursor κ it cls ∗
      ⌜observed_next hooks max it w None None after ∧ position_at after it = Some Exhausted⌝.
  Proof.
    iIntros "Hs Hit Hr Hcall Hdrop".
    iDestruct (active_position with "Hs Hit") as %Hpos.
    iDestruct (active_live with "Hs Hit") as %Hlive.
    iMod ("Hcall" with "Hs Hit") as (value mid rs) "(Hs & #Hdone & Hv & %Hcall)".
    iAssert ⌜live (iterator_heap mid) it⌝%I as %Hmid.
    { iDestruct "Hs" as "[Hs _]". iApply (sequence_root_live with "Hs Hr"). }
    iDestruct (terminal_position _ _ _ _ _ _ _ Hmid with "Hs Hdone") as %[Hterminal _].
    iMod ("Hdrop" $! value mid rs with "[//] Hdone Hs Hv") as (after final) "[Hs %Hdrop]".
    iAssert ⌜live (iterator_heap after) it⌝%I as %Hafter.
    { iDestruct "Hs" as "[Hs _]". iApply (sequence_root_live with "Hs Hr"). }
    iDestruct (terminal_position _ _ _ _ _ _ _ Hafter with "Hs Hdone") as %[Hstill _].
    iModIntro. iExists after, final. iFrame "Hs Hr Hdone". iPureIntro. split; last done.
    eapply recursive_exhaustion; eassumption.
  Qed.
End Storage.

Section Clients.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (cursor_entry Id)}.
  Context {E Handle V : Type}.
  Variable γ : object_names.
  Variable η κ : gname.
  Variable ex : E -> Id.
  Variable hooks : iterator_hooks Id E.
  Variable max : Z.

  Definition iterator_runtime w err : iProp Σ :=
    (∃ roots, iterator_store γ η κ w roots ∗ indicator_root γ ex err)%I.

  Variable receiver owns : Handle -> Id -> iProp Σ.
  Variable denotes : V -> option Handle -> Prop.

  Lemma run_terminal_next entry p it cls w :
    generic_next_spec iterator_runtime receiver owns denotes iterator_features
      (advance_cursor hooks max) (is_stop_error hooks) (clear_error hooks) entry -∗
    terminal_cursor κ it cls -∗ root γ it -∗ receiver p it -∗ iterator_runtime w None -∗
    run entry p (λ v, root γ it ∗ receiver p it ∗ optional_owned denotes owns None v ∗
      iterator_runtime w None)%I.
  Proof.
    iIntros "Hentry #Hdone Hr Hp Hw".
    iAssert ⌜position_at w it = Some Exhausted ∧ supports CheckIterator
      (iterator_features w it) = true⌝%I as %[Hterminal Hiter].
    { iDestruct "Hw" as (roots) "[Hs _]".
      iAssert ⌜live (iterator_heap w) it⌝%I as %Hlive.
      { iDestruct "Hs" as "[Hs _]". iApply (sequence_root_live with "Hs Hr"). }
      iApply (terminal_position _ _ _ _ _ _ _ Hlive with "Hs Hdone"). }
    have Hknown : forall out after, advance_cursor hooks max it w out after ->
      out = Returned None /\ after = w.
    { intros out after Hnext.
      destruct (exhausted_next (stored_iterators hooks) (stored_effects hooks) max
        it w out after Hterminal Hnext). done. }
    iPoseProof (run_next_return iterator_runtime receiver owns denotes iterator_features
      (advance_cursor hooks max) (is_stop_error hooks) (clear_error hooks) entry p it w
      None w Hiter Hknown
      with "Hentry Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "H". by iFrame.
  Qed.
End Clients.

Section Growth.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (cursor_entry Id)}.
  Context {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable hooks : iterator_hooks Id E.
  Variable max : Z.
  Implicit Types (γ : object_names) (η κ : gname) (w : iterator_world Id)
    (roots : gmultiset Id) (it x cls value : Id) (items : list Id).

  (* Reaching the old length does not itself exhaust an iterator. A
     later append is visible if it precedes the next unsuccessful probe. *)
  Lemma append_then_yield γ η κ w roots it cls x header items value :
    let n := Z.of_nat (length items) in
    let grown := change_source w x header (Published ListPayload (items ++ [value])) in
    let after := next_position grown it cls x n in
    (n < max)%Z -> iterator_store γ η κ w roots -∗
    active_cursor γ κ it cls (AtIndex x n) -∗
    published γ η x 1 header ListPayload items -∗ root γ value ==∗
    iterator_store γ η κ after (roots ⊎ {[+ value +]}) ∗
    active_cursor γ κ it cls (AtIndex x (n+1)) ∗
    published γ η x 1 header ListPayload (items ++ [value]) ∗ root γ value ∗ root γ value ∗
    ⌜observed_next hooks max it grown (Some value) None after⌝.
  Proof.
    iIntros (n grown after Hlimit) "Hs Hit Hseq Hv".
    iMod (cursor_append effects with "Hs Hseq Hv") as "(Hs & Hseq & Hv & _)".
    have Hn : (0 <= n < max)%Z by unfold n; lia.
    have Hindex : at_index (items ++ [value]) n = Some value.
    { have Hnonneg : (n <? 0)%Z = false by apply Z.ltb_ge; lia.
      rewrite /at_index Hnonneg /n Nat2Z.id nth_error_app2; last done.
      by rewrite Nat.sub_diag. }
    iMod (yield_at hooks max γ η κ grown roots it cls x n 1 header ListPayload
      (items ++ [value]) value Hn Hindex
      with "Hs Hit Hseq") as "(Hs & Hit & Hseq & Hitem & Hnext)". by iFrame.
  Qed.

  (* Once a failed probe has detached the sequence, even a release
     callback appending that same item cannot restart this iterator. *)
  Lemma append_during_release γ η κ w roots it cls x header items value e :
    let n := Z.of_nat (length items) in
    let detached := install_cursor w it cls Exhausted in
    let grown := change_source detached x header (Published ListPayload (items ++ [value])) in
    (n < max)%Z -> past_end hooks x n w e w -> is_range_error hooks e = true ->
    clear_error hooks e w w -> release_sources hooks [x] detached grown ->
    iterator_store γ η κ w roots -∗ active_cursor γ κ it cls (AtIndex x n) -∗
    published γ η x 1 header ListPayload items -∗ root γ value ==∗
    ∃ rs, iterator_store γ η κ grown rs ∗ terminal_cursor κ it cls ∗
      object_fact γ it 1 (cursor_record cls Exhausted) ∗
      published γ η x 1 header ListPayload (items ++ [value]) ∗ root γ value ∗
      ⌜observed_next hooks max it w None None grown ∧
        (∀ result err after, observed_next hooks max it grown result err after <->
           result = None ∧ err = None ∧ after = grown)⌝.
  Proof.
    iIntros (n detached grown Hlimit Herr Hrange Hdismiss Hrelease) "Hs Hit Hseq Hv".
    iDestruct (source_position with "Hs Hseq") as %[Hitems _].
    have Hn : (0 <= n < max)%Z by unfold n; lia.
    have Hnone : at_index items n = None.
    { have Hnonneg : (n <? 0)%Z = false by apply Z.ltb_ge; lia.
      by rewrite /at_index Hnonneg /n Nat2Z.id nth_error_None. }
    iMod (finish_index hooks max γ η κ w roots it cls x n items e
      (λ after, ⌜after = grown⌝ ∗ published γ η x 1 header ListPayload (items ++ [value]) ∗
        root γ value)%I Hn Hitems Hnone Herr Hrange Hdismiss with "Hs Hit [Hseq Hv]")
      as (after rs) "(Hs & #Hdone & Hd & (-> & Hseq & Hv) & %Hnext)".
    { iIntros (rs) "_ Hs Hx".
      iMod (cursor_append effects with "Hs Hseq Hv") as "([Hs Hrest] & Hseq & Hv & _)".
      iMod (release_sequence_root with "Hs Hx") as "Hs".
      iModIntro. iExists grown, _. by iFrame. }
    iAssert ⌜live (iterator_heap grown) it⌝%I as %Hlive.
    { iDestruct "Hs" as "[(_ & Hs & _) _]".
      iDestruct (object_lookup with "Hs Hd") as %Hd. iPureIntro. by eexists. }
    iDestruct (terminal_position _ _ _ _ _ _ _ Hlive with "Hs Hdone") as %[Hterminal _].
    iModIntro. iExists rs. iFrame "Hs Hdone Hd Hseq Hv".
    iPureIntro. split; first done. intros. by apply terminal_next.
  Qed.
End Growth.
