From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Collections
  SequenceStorage DictWalk DictStorage GraphCursor ContainerAllocation ContainerPlan.

(* A bounded dictionary allocator. A copy duplicates the ordered rows
   shallowly, drops holes and uses a fresh ordinary dictionary header. *)
Record config (Id : Type) := Config {
  candidate : Id;
  dict_class : Id;
  memory_error : Id
}.
Arguments Config {Id} _ _ _.
Arguments candidate {Id} _.
Arguments dict_class {Id} _.
Arguments memory_error {Id} _.

Section Factory.
  Context `{Countable Id}.
  Variable p : config Id.
  Local Notation state := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Local Notation address := (candidate p).
  Local Notation cls := (dict_class p).
  Implicit Types (w next : state) (x : Id) (xs : cells Id) (src : option Id).

  Definition compact xs := Some <$> live_entries xs.
  Definition fresh_header := SequenceHeader cls ∅ [].
  Definition blueprint xs := Plan [] (Allocate address cls (Rows xs)).
  Definition install_rows w xs := put_dictionary w address fresh_header xs.
  Definition describe w src :=
    match src with
    | None => Some (blueprint [])
    | Some x => if bool_decide (x = address) then None
                else (λ xs, blueprint (compact xs)) <$> stored_cells w x
    end.
  Definition exact w x :=
    match dictionaries w !! x with
    | Some (h,_) => bool_decide (sequence_class h = cls)
    | None => false
    end.
  Definition reserve w src := answer describe (memory_error p) w src.
  Definition finish w src := after describe w src.
  Definition operation := allocate describe (memory_error p).

  Definition model : collection_model state Id Id := {|
    arrays := arrays GraphCursor.tables;
    entries := stored_entries;
    exact_dict := exact;
    exact_array := exact_array GraphCursor.tables;
    materialize path x w snapshot r next :=
      match path with
      | CopyDict => snapshot = w /\ operation (Some x) w r next
      | _ => False
      end;
    new_dict := operation None;
    detach := detach GraphCursor.tables;
    drop_entries := drop_entries GraphCursor.tables;
    build_set := build_set GraphCursor.tables;
    set_elements := set_elements GraphCursor.tables
  |}.

  Lemma compact_entries xs : live_entries (compact xs) = live_entries xs.
  Proof. rewrite /compact. induction xs as [|[[k v]|] xs IH]; simpl; by rewrite ?IH. Qed.

  Lemma compact_refs xs : cell_refs (compact xs) = cell_refs xs.
  Proof.
    rewrite /compact. induction xs as [|[[k v]|] xs IH]; simpl; by rewrite ?IH.
  Qed.

  Lemma exact_result w xs : exact (install_rows w xs) address = true.
  Proof. by rewrite /exact /install_rows /= lookup_insert_eq /= bool_decide_true. Qed.

  Lemma installed w src xs :
    describe w src = Some (blueprint xs) ->
    reserve w src = Returned address /\ finish w src = install_rows w xs \/
    reserve w src = Raised (memory_error p) /\ finish w src = w.
  Proof.
    intros Hdescribe.
    rewrite /reserve /finish /answer /selected /after /choose Hdescribe /jobs /blueprint /=.
    destruct (available w (Allocate address cls (Rows xs))); [by left|by right].
  Qed.

  Lemma description w src b :
    describe w src = Some b ->
    match src with
    | None => b = blueprint []
    | Some x => ∃ xs, x ≠ address /\ stored_cells w x = Some xs /\ b = blueprint (compact xs)
    end.
  Proof.
    destruct src as [x|]; last by intros [= <-]. rewrite /describe. case_bool_decide;
      first discriminate. destruct (stored_cells w x) as [xs|]; last discriminate.
    intros [= <-]. by exists xs.
  Qed.

  Lemma new_shape w x :
    reserve w None = Returned x ->
    x = address /\ exact (finish w None) x = true /\ stored_entries (finish w None) x = Some [].
  Proof.
    intros Hout. destruct (installed w None [] eq_refl) as [[Hgood Hnext]|[Hbad _]];
      last congruence. rewrite Hnext. have -> : x = address by congruence.
    split; first done. split; [apply exact_result|exact (updated_entries w address fresh_header [])].
  Qed.

  Lemma copy_shape w x y :
    reserve w (Some x) = Returned y ->
    ∃ xs, stored_cells w x = Some xs /\ x ≠ y /\ y = address /\
      finish w (Some x) = install_rows w (compact xs) /\
      exact (finish w (Some x)) y = true /\
      stored_cells (finish w (Some x)) x = Some xs /\
      stored_entries (finish w (Some x)) y = Some (live_entries xs).
  Proof.
    intros Hout. destruct (describe w (Some x)) as [b|] eqn:Hdesc; last first.
    { rewrite /reserve /answer /selected /choose Hdesc in Hout. discriminate. }
    destruct (description w _ _ Hdesc) as (xs & Hne & Hxs & ->).
    destruct (installed _ _ _ Hdesc) as [[Hgood Hnext]|[Hbad _]]; last congruence.
    have -> : y = address by congruence. rewrite Hnext. exists xs.
    split; first done. split; first done. split; first done. split; first done.
    split; first apply exact_result. split.
    - rewrite /install_rows /stored_cells /= lookup_insert_ne; [done|congruence].
    - by rewrite /install_rows updated_entries compact_entries.
  Qed.

  Lemma new_at w : effect_at (dict_new_call model) w (reserve w None) (finish w None).
  Proof.
    intros r next. rewrite /dict_new_call. split; first by intros [[-> ->] _].
    intros [-> ->]. split; first done. destruct (reserve w None) eqn:Hout; last done.
    exact (proj2 (new_shape _ _ Hout)).
  Qed.

  Lemma copy_at w x :
    effect_at (collect_call model DictCopy x) w (reserve w (Some x)) (finish w (Some x)).
  Proof.
    intros r next. split; first by intros (snapshot & [_ [-> ->]] & _).
    intros [-> ->]. exists w. split; first done.
    destruct (reserve w (Some x)) as [y|] eqn:Hout; last done.
    destruct (copy_shape _ _ _ Hout) as (xs & _ & Hne & _ & _ & Hexact & _).
    split; [done|congruence].
  Qed.

  Lemma ready_rows w xs :
    graph w !! address = None -> is_class (graph w) cls ->
    items_live (sequence_part w) (cell_refs xs) ->
    prepare w (jobs (blueprint xs)) = Some (install_rows w xs).
  Proof.
    intros Hfresh Hclass Hitems. apply prepare_one. split; last done. by repeat split.
  Qed.

  Lemma ready_copy w x xs :
    heap_closed (graph w) -> dict_consistent w ->
    graph w !! address = None -> is_class (graph w) cls ->
    stored_cells w x = Some xs ->
    describe w (Some x) = Some (blueprint (compact xs)) /\
    prepare w (jobs (blueprint (compact xs))) = Some (install_rows w (compact xs)).
  Proof.
    intros Hclosed Hdict Hfresh Hclass Hxs.
    have Hrow : ∃ h, dictionaries w !! x = Some (h,xs).
    { rewrite /stored_cells in Hxs. destruct (dictionaries w !! x) as [[h slots]|];
        last discriminate. injection Hxs as <-. by exists h. }
    destruct Hrow as [h Hrow]. have Hlive := proj2 (Hdict _ _ _ Hrow).
    have Hne : x ≠ address.
    { intros ->. rewrite /object_at Hfresh in Hlive. discriminate. }
    split.
    - by rewrite /describe bool_decide_false // Hxs.
    - apply ready_rows; [done|done|]. rewrite compact_refs.
      exact (dictionary_refs_live w x h xs Hclosed Hlive).
  Qed.

  Lemma occupied w src :
    graph w !! address ≠ None -> choose describe w src = None.
  Proof.
    intros Hused. rewrite /choose. destruct (describe w src) as [b|] eqn:Hdesc; last done.
    have Hshape : ∃ xs, b = blueprint xs.
    { have Hb := description w src b Hdesc. destruct src.
      - destruct Hb as [xs [_ [_ ->]]]. by exists (compact xs).
      - by exists []. }
    destruct Hshape as [xs ->]. rewrite /jobs /blueprint /= /available /=.
    by rewrite bool_decide_false.
  Qed.
End Factory.
