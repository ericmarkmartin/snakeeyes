From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Protocol Iteration IteratorObjects.

(* Cursor positions are separate from the sequence's current contents.
   Moving an index changes no heap edge. Exhaustion removes all sources. *)
Definition cursor_sources {Id} (position : cursor Id) : list Id :=
  match position with
  | AtIndex seq _ => [seq]
  | Until fn sentinel => [fn; sentinel]
  | Exhausted => []
  end.

Definition cursor_record {Id} (cls : Id) position :=
  ObjectRecord cls Ordinary ∅ (cursor_sources position).
Definition cursor_entry Id := (Id * cursor Id)%type.

Record iterator_world (Id : Type) `{Countable Id} := IteratorWorld {
  sequence_data : sequence_world Id;
  cursors : gmap Id (cursor_entry Id)
}.
Arguments iterator_world _ {_ _}.
Arguments IteratorWorld {Id _ _} _ _.
Arguments sequence_data {Id _ _} _.
Arguments cursors {Id _ _} _.

Section Storage.
  Context `{Countable Id}.
  Implicit Types (w : iterator_world Id) (it x cls : Id) (position : cursor Id).

  Definition iterator_heap w := sequence_heap (sequence_data w).
  (* The table retains historical exhaustion entries for retired IDs.
     A retired iterator is no longer observable through inspect. *)
  Definition position_at w it :=
    match iterator_heap w !! it with
    | Some (Some _) => snd <$> (cursors w !! it)
    | _ => None
    end.

  Lemma position_visible w it cls position :
    live (iterator_heap w) it -> cursors w !! it = Some (cls, position) ->
    position_at w it = Some position.
  Proof. intros [d Hd] Hit. by rewrite /position_at Hd Hit. Qed.

  Definition cursor_consistent w :=
    forall it cls position, cursors w !! it = Some (cls, position) ->
      payloads (sequence_data w) !! it = None /\
      (object_at (iterator_heap w) it (cursor_record cls position) \/
        (position = Exhausted /\ iterator_heap w !! it = Some None)).

  Definition install_cursor w it cls position :=
    IteratorWorld
      (SequenceWorld (<[it := Some (cursor_record cls position)]> (iterator_heap w))
        (payloads (sequence_data w)))
      (<[it := (cls, position)]> (cursors w)).

  Definition retire_iterator w it :=
    IteratorWorld (SequenceWorld (<[it := None]> (iterator_heap w)) (payloads (sequence_data w)))
      (cursors w).

  Lemma retired_invisible w it :
    position_at (retire_iterator w it) it = None.
  Proof. by rewrite /position_at /iterator_heap /= lookup_insert_eq. Qed.

  Definition next_position w it cls x (n : Z) :=
    IteratorWorld (sequence_data w)
      (<[it := (cls, AtIndex x (n+1))]> (cursors w)).

  Definition change_source w x header phase :=
    IteratorWorld (put_payload (sequence_data w) x header phase) (cursors w).

  Lemma installed_position w it cls position :
    position_at (install_cursor w it cls position) it = Some position.
  Proof. by rewrite /position_at /iterator_heap /= !lookup_insert_eq. Qed.

  Lemma install_consistent w it cls position :
    cursor_consistent w -> payloads (sequence_data w) !! it = None ->
    cursor_consistent (install_cursor w it cls position).
  Proof.
    intros Hcur Hfree y c pos. rewrite /object_at /iterator_heap /=.
    destruct (decide (it = y)) as [->|Hne].
    - rewrite !lookup_insert_eq. intros [= <- <-]. auto.
    - rewrite !lookup_insert_ne //. apply Hcur.
  Qed.

  Lemma install_preserves_payloads w it cls position :
    consistent (sequence_data w) -> payloads (sequence_data w) !! it = None ->
    consistent (sequence_data (install_cursor w it cls position)).
  Proof.
    intros Hseq Hfree y hdr phase. simpl. intros Hy.
    have Hne : it <> y by intros ->; rewrite Hfree in Hy; discriminate.
    rewrite /object_at lookup_insert_ne //. exact (Hseq _ _ _ Hy).
  Qed.

  Lemma change_source_consistent w x header phase :
    cursor_consistent w -> cursors w !! x = None -> cursor_consistent (change_source w x header phase).
  Proof.
    intros Hcur Hfree y c pos Hy. simpl in Hy.
    have Hne : x <> y by intros ->; rewrite Hfree in Hy; discriminate.
    rewrite /object_at /iterator_heap /= !lookup_insert_ne //. exact (Hcur _ _ _ Hy).
  Qed.

  Lemma move_consistent w it cls x n :
    cursor_consistent w -> cursors w !! it = Some (cls, AtIndex x n) ->
    cursor_consistent (next_position w it cls x n).
  Proof.
    intros Hcur Hit y c pos. simpl. destruct (decide (it = y)) as [->|Hne].
    - rewrite lookup_insert_eq. intros [= <- <-].
      destruct (Hcur _ _ _ Hit) as [Hfree [Hlive|[Hbad _]]]; last discriminate.
      split; first done. by left.
    - rewrite lookup_insert_ne //. apply Hcur.
  Qed.

  Lemma retired_consistent w it cls :
    cursor_consistent w -> cursors w !! it = Some (cls, Exhausted) ->
    cursor_consistent (retire_iterator w it).
  Proof.
    intros Hcur Hit y c pos Hy. simpl in Hy.
    destruct (Hcur _ _ _ Hy) as [Hnone Hobj]. split; first done.
    rewrite /object_at /iterator_heap /=. destruct (decide (it = y)) as [->|Hne].
    - rewrite Hit in Hy. injection Hy as <- <-. rewrite lookup_insert_eq. auto.
    - by rewrite lookup_insert_ne.
  Qed.

  Lemma retirement_preserves_payloads w it :
    consistent (sequence_data w) -> payloads (sequence_data w) !! it = None ->
    consistent (sequence_data (retire_iterator w it)).
  Proof.
    intros Hseq Hfree y hdr phase. simpl. intros Hy.
    have Hne : it <> y by intros ->; rewrite Hfree in Hy; discriminate.
    rewrite /object_at lookup_insert_ne //. exact (Hseq _ _ _ Hy).
  Qed.

  Lemma cursor_record_valid w cls position :
    is_class (iterator_heap w) cls -> items_live (sequence_data w) (cursor_sources position) ->
    record_valid (iterator_heap w) (cursor_record cls position).
  Proof.
    intros Hcls Hitems. split.
    - intros y [[<-|Hbad]|[(key & Hfield)|[Hedge|Hbad]]]; try contradiction.
      + by apply live_class.
      + rewrite /= lookup_empty in Hfield. discriminate.
      + by apply Hitems.
    - intros y [<-|Hbad]; [done|contradiction].
  Qed.

  Lemma cursor_edges_live w it cls position :
    heap_closed (iterator_heap w) ->
    object_at (iterator_heap w) it (cursor_record cls position) ->
    items_live (sequence_data w) (cursor_sources position).
  Proof.
    intros Hclosed Hit y Hy. apply (proj1 (Hclosed _ _ Hit)). by right; right; left.
  Qed.

  (* Removing sources introduces no strong edges. Reuse the closure
     result for ordinary records with a changing list of strong edges. *)
  Lemma detach_closed w it cls position :
    heap_closed (iterator_heap w) ->
    object_at (iterator_heap w) it (cursor_record cls position) ->
    heap_closed (iterator_heap (install_cursor w it cls Exhausted)).
  Proof.
    intros Hclosed Hit. set (hdr := SequenceHeader cls ∅ []).
    have Hedge : cursor_record cls position =
        sequence_record hdr (Published ListPayload (cursor_sources position))
      by rewrite /sequence_record /= occupied_full app_nil_r.
    rewrite Hedge in Hit.
    eapply (change_payload_closed (sequence_data w) it hdr _
      (Published ListPayload []) Hclosed Hit). by intros y Hy; inversion Hy.
  Qed.
End Storage.

(* A profile for direct indexed access to published list and tuple
   storage. Subclasses whose item access can invoke user code use the
   more general item_at relation of IteratorObjects. *)
Record iterator_hooks (Id E : Type) `{Countable Id} := {
  cursor_class : cursor Id -> Id;
  allocation_failure : cursor Id -> iterator_world Id -> E -> iterator_world Id -> Prop;
  invalid_source : Id -> iterator_world Id -> E -> iterator_world Id -> Prop;
  past_end : Id -> Z -> iterator_world Id -> E -> iterator_world Id -> Prop;
  index_overflow : iterator_world Id -> E -> iterator_world Id -> Prop;
  is_range_error : E -> bool;
  is_stop_error : E -> bool;
  call_source : Id -> iterator_world Id -> api_result Id E -> iterator_world Id -> Prop;
  compare_sentinel : Id -> Id -> iterator_world Id -> api_result bool E -> iterator_world Id -> Prop;
  clear_error : E -> iterator_world Id -> iterator_world Id -> Prop;
  release_sources : list Id -> iterator_world Id -> iterator_world Id -> Prop;
  release_value : Id -> option E -> iterator_world Id -> iterator_world Id -> Prop
}.
Arguments iterator_hooks _ _ {_ _}.
Arguments cursor_class {Id E _ _} _.
Arguments allocation_failure {Id E _ _} _.
Arguments invalid_source {Id E _ _} _.
Arguments past_end {Id E _ _} _.
Arguments index_overflow {Id E _ _} _.
Arguments is_range_error {Id E _ _} _.
Arguments is_stop_error {Id E _ _} _.
Arguments call_source {Id E _ _} _.
Arguments compare_sentinel {Id E _ _} _.
Arguments clear_error {Id E _ _} _.
Arguments release_sources {Id E _ _} _.
Arguments release_value {Id E _ _} _.

Section Operations.
  Context `{Countable Id} {E : Type}.
  Variable hooks : iterator_hooks Id E.
  Implicit Types (w after : iterator_world Id) (it x cls : Id) (position : cursor Id).

  Definition current_items w x :=
    match payloads (sequence_data w) !! x with
    | Some (_, Published _ items) => Some items
    | _ => None
    end.

  (* Structural projection for CheckSequence and CheckIterator only. *)
  Definition iterator_features w x cap :=
    match cap with
    | NextSlot => bool_decide (is_Some (position_at w x))
    | SequenceItem => bool_decide (is_Some (current_items w x))
    | _ => false
    end.

  Definition allocate_cursor position w (out : api_result Id E) after :=
    match out with
    | Raised e => allocation_failure hooks position w e after
    | Returned it => iterator_heap w !! it = None /\
        is_class (iterator_heap w) (cursor_class hooks position) /\
        items_live (sequence_data w) (cursor_sources position) /\
        after = install_cursor w it (cursor_class hooks position) position
    end.

  Definition stored_iterators : iterator_model (iterator_world Id) Id E :=
    {| features := iterator_features; inspect := position_at;
       allocate := allocate_cursor; reject_source := invalid_source hooks |}.

  Definition probe x n w (out : api_result Id E) after :=
    exists items, current_items w x = Some items /\
      match at_index items n with
      | Some value => out = Returned value /\ after = w
      | None => exists e, past_end hooks x n w e after /\
                          is_range_error hooks e = true /\ out = Raised e
      end.

  Definition move_cursor it w after :=
    match cursors w !! it with
    | Some (cls, AtIndex x n) => after = next_position w it cls x n
    | Some (_, Exhausted) => after = w
    | _ => False
    end.

  Definition detach it w after :=
    exists cls position, cursors w !! it = Some (cls, position) /\
      release_sources hooks (cursor_sources position) (install_cursor w it cls Exhausted) after.

  Definition stored_effects : cursor_effects (iterator_world Id) Id E :=
    {| item_at := probe; overflow := index_overflow hooks;
       index_error := is_range_error hooks; stop_error := is_stop_error hooks;
       increment := move_cursor; no_args := call_source hooks; equal := compare_sentinel hooks;
       dismiss := clear_error hooks; clear := detach; drop := release_value hooks |}.

  Definition advance_cursor := cursor_next stored_iterators stored_effects.
  Definition observed_next max :=
    next_call (advance_cursor max) (is_stop_error hooks) (clear_error hooks).

  Lemma create_stored src w it :
    let pos := initial_cursor src in
    let cls := cursor_class hooks pos in
    let after := install_cursor w it cls pos in
    (match src with ByIndex x => is_Some (current_items w x) | ByCall _ _ => True end) ->
    iterator_heap w !! it = None ->
    is_class (iterator_heap w) cls -> items_live (sequence_data w) (cursor_sources pos) ->
    create_iterator stored_iterators src w (Returned it) after.
  Proof.
    intros pos cls after Hsrc Hfresh Hclass Hlive.
    have Hsupported : supports CheckIterator (iterator_features after it) = true.
    { simpl. apply bool_decide_true. exists pos. apply installed_position. }
    have Hpos : position_at w it = None by rewrite /position_at Hfresh.
    have Hready := installed_position w it cls pos.
    rewrite /create_iterator. destruct src as [x|fn sentinel].
    - simpl in Hsrc. simpl. rewrite (bool_decide_true _ Hsrc). done.
    - done.
  Qed.

  Variable max : Z.

  Lemma stored_yield w it cls x n items value out after :
    live (iterator_heap w) it -> cursors w !! it = Some (cls, AtIndex x n) ->
    (0 <= n < max)%Z ->
    current_items w x = Some items -> at_index items n = Some value ->
    advance_cursor max it w out after <->
    out = Returned (Some value) /\ after = next_position w it cls x n.
  Proof.
    intros Hlive Hit Hn Hitems Hvalue.
    have Hpos := position_visible _ _ _ _ Hlive Hit.
    have Hne : Z.eqb n max = false by apply Z.eqb_neq; lia.
    rewrite /advance_cursor /cursor_next /index_step /bump /stored_iterators /stored_effects
      /move_cursor /= Hpos /= Hne /=.
    split.
    - intros (r & mid & (xs & Hxs & Hlookup) & Hbump).
      rewrite Hitems in Hxs. injection Hxs as <-. rewrite Hvalue in Hlookup.
      destruct Hlookup as [-> ->]. simpl in Hbump. rewrite Hit in Hbump. naive_solver.
    - intros [-> ->]. exists (Returned value), w. split.
      + exists items. by rewrite Hvalue.
      + rewrite Hit Hpos /=. split; last done. split; first done. split; first done.
        eapply position_visible; first exact Hlive. simpl. by rewrite lookup_insert_eq.
  Qed.

  (* Constructing and dismissing the bounds error may themselves reenter.
     Detach the sources present after those effects. *)
  Lemma past_end_stop w it cls x n items e raised cleaned current c after :
    live (iterator_heap w) it -> cursors w !! it = Some (cls, AtIndex x n) ->
    (0 <= n < max)%Z ->
    current_items w x = Some items -> at_index items n = None ->
    past_end hooks x n w e raised -> is_range_error hooks e = true ->
    clear_error hooks e raised cleaned -> cursors cleaned !! it = Some (c, current) ->
    release_sources hooks (cursor_sources current) (install_cursor cleaned it c Exhausted) after ->
    position_at after it = Some Exhausted ->
    observed_next max it w None None after.
  Proof.
    intros Hlive Hit Hn Hitems Hnone Herr Hrange Hdismiss Hcurrent Hrelease Hafter. apply NextReturn.
    have Hpos := position_visible _ _ _ _ Hlive Hit.
    have Hne : Z.eqb n max = false by apply Z.eqb_neq; lia.
    rewrite /advance_cursor /cursor_next /index_step /stored_iterators /= Hpos /= Hne.
    exists (Raised e), raised. split.
    - exists items. rewrite Hnone. split; first done. by exists e.
    - simpl. rewrite Hrange. exists cleaned. split; first done. split; last done.
      split; last done. by exists c, current.
  Qed.

  Lemma terminal_next w it value err after :
    position_at w it = Some Exhausted ->
    observed_next max it w value err after <->
    value = None /\ err = None /\ after = w.
  Proof.
    intros Hdone. split.
    - intros Hnext. inversion Hnext as [item final Hr|e mid final Hr _ _|e final Hr _];
        unfold advance_cursor, cursor_next, stored_iterators in Hr;
        simpl in Hr; rewrite Hdone in Hr; naive_solver.
    - intros [-> [-> ->]]. apply NextReturn.
      by rewrite /advance_cursor /cursor_next /stored_iterators /= Hdone.
  Qed.

  Lemma recursive_exhaustion w it cls fn sentinel value mid after :
    live (iterator_heap w) it -> cursors w !! it = Some (cls, Until fn sentinel) ->
    call_source hooks fn w (Returned value) mid -> position_at mid it = Some Exhausted ->
    release_value hooks value None mid after -> observed_next max it w None None after.
  Proof.
    intros Hlive Hit Hcall Hdone Hdrop. apply NextReturn.
    have Hpos := position_visible _ _ _ _ Hlive Hit.
    rewrite /advance_cursor /cursor_next /stored_iterators /= Hpos /call_step.
    exists (Returned value), mid. simpl. by rewrite Hdone.
  Qed.
End Operations.
