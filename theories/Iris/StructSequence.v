From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed Construction StructSequence.
From SnakeEyes.Iris Require Import Ownership Allocation Contract.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id}.

  (* Storage order, including holes, belongs to the private builder.
     Its projection to the graph only remembers the strong edges. *)
  Local Lemma graph_fill γ h roots x cls d slots n item :
    at_index slots n = Some None ->
    let full := row cls d (replace_at slots n (Some item)) in
    object_store γ h roots -∗ object_fact γ x 1 (row cls d slots) -∗ root γ item ==∗
    object_store γ (<[x := Some full]> h) (roots ∖ {[+ item +]}) ∗
    object_fact γ x 1 full.
  Proof.
    iIntros (_ full) "Hs Hx Hy".
    iDestruct (root_live with "Hs Hy") as %Hy.
    iDestruct (object_lookup with "Hs Hx") as %Hx.
    iMod (root_release with "Hs Hy") as "(%Hclosed & %Hlive & Hmap & Hauth)".
    iMod (ghost_map_update (Some full) with "Hmap Hx") as "[Hmap Hx]".
    iModIntro. rewrite /object_store /object_fact. iFrame.
    iPureIntro. split; first exact (fill_closed _ _ _ _ _ n _ Hclosed Hx Hy).
    intros y Hroot. by apply live_insert, Hlive.
  Qed.

  Lemma graph_retain_field γ h roots x q cls d slots n item :
    at_index slots n = Some (Some item) ->
    object_store γ h roots -∗ object_fact γ x q (row cls d slots) ==∗
    object_store γ h (roots ⊎ {[+ item +]}) ∗ object_fact γ x q (row cls d slots) ∗ root γ item.
  Proof.
    iIntros (Hn) "Hs Hx". iDestruct (object_lookup with "Hs Hx") as %Hx.
    iDestruct (store_closed with "Hs") as %Hclosed. iFrame "Hx".
    iApply (root_acquire with "Hs"). exact (field_live _ _ _ _ _ _ _ Hclosed Hx Hn).
  Qed.
  (* The graph projection loses the positions of unfilled fields.
     A second authoritative map keeps the exact order until publication.
     A persistent copy after publication fixes the order, not liveness. *)
  Context `{!ghost_mapG Σ Id (description * list (option Id))}.
  Implicit Types (x cls item : Id) (d : description) (slots : list (option Id))
    (table : gmap Id (description * list (option Id))).

  Definition row_table η table : iProp Σ := ghost_map_auth η 1 table.

  Definition private_row γ η x cls d slots :=
    (⌜length slots = arity d⌝ ∗ root γ x ∗ object_fact γ x 1 (row cls d slots) ∗
      x ↪[η] (d,slots))%I.

  Definition published_row γ η x q cls d (items : list Id) :=
    (⌜length items = arity d⌝ ∗ object_fact γ x q (row cls d (Some <$> items)) ∗
      x ↪[η]□ (d,Some <$> items))%I.

  Lemma empty_row_table : ⊢ |==> ∃ η, row_table η ∅.
  Proof. apply ghost_map_alloc_empty. Qed.

  Lemma start_row γ η h roots table x cls d :
    h !! x = None -> table !! x = None -> is_class h cls ->
    let slots := @vacant_fields Id d in
    row_table η table -∗ object_store γ h roots ==∗
    row_table η (<[x := (d,slots)]> table) ∗
    object_store γ (<[x := Some (row cls d slots)]> h) (roots ⊎ {[+ x +]}) ∗
    private_row γ η x cls d slots.
  Proof.
    iIntros (Hfresh Hnew Hcls slots) "Ht Hs".
    iMod (ghost_map_insert x (d, slots) with "Ht") as "[$ Hslot]"; first done.
    iMod (object_allocate _ _ _ x (row cls d slots) Hfresh with "Hs") as "[Hs Hx]".
    { have Hc := fresh_class_preserved _ _ (row cls d slots) _ Hfresh Hcls.
      split; intros y Hy.
      - apply row_edges in Hy as [<-|Hy]; first by apply live_class.
        unfold slots, vacant_fields, vacant in Hy. apply list_elem_of_In in Hy.
        by apply repeat_spec in Hy.
      - apply (proj2 (proj2 (row_is_instance _ _ _))) in Hy. by subst y. }
    iMod (root_acquire _ _ _ x with "Hs") as "[$ Hr]".
    { exists (row cls d slots). by rewrite /object_at lookup_insert_eq. }
    iModIntro. rewrite /private_row. iFrame.
    iPureIntro. by rewrite /slots /vacant_fields /vacant repeat_length Nat2Z.id.
  Qed.

  Lemma fill_slot γ η h roots table x cls d slots n item :
    at_index slots n = Some None ->
    let updated := replace_at slots n (Some item) in
    row_table η table -∗ object_store γ h roots -∗
    private_row γ η x cls d slots -∗ root γ item ==∗
    row_table η (<[x := (d,updated)]> table) ∗
    object_store γ (<[x := Some (row cls d updated)]> h) (roots ∖ {[+ item +]}) ∗
    private_row γ η x cls d updated.
  Proof.
    iIntros (Hhole updated) "Ht Hs (%Hlen & Hr & Hx & Hslot) Hy".
    iMod (graph_fill _ _ _ _ _ _ _ n _ Hhole with "Hs Hx Hy") as "[$ Hx]".
    iMod (ghost_map_update (d, updated) with "Ht Hslot") as "[$ Hslot]".
    iModIntro. rewrite /private_row. iFrame. iPureIntro.
    by rewrite /updated (proj1 (field_filled slots n item Hhole)).
  Qed.

  Lemma freeze_row γ η x cls d (items : list Id) :
    private_row γ η x cls d (Some <$> items) ==∗
    root γ x ∗ published_row γ η x 1 cls d items.
  Proof.
    iIntros "(%Hlen & $ & Hx & Hslot)".
    iMod (ghost_map_elem_persist with "Hslot") as "#Hslot".
    iModIntro. rewrite /published_row. iFrame "Hslot Hx".
    iPureIntro. by rewrite length_fmap in Hlen.
  Qed.

  Lemma row_agreement γ η x p q cls cls' d d' items items' :
    published_row γ η x p cls d items -∗ published_row γ η x q cls' d' items' -∗
    ⌜d = d' ∧ items = items' ∧ cls = cls'⌝.
  Proof.
    iIntros "(_ & Hx & Ha) (_ & Hx' & Hb)".
    iDestruct (object_agree with "Hx Hx'") as %Hrow.
    iDestruct (ghost_map_elem_agree with "Ha Hb") as %[= Hdesc Hitems].
    iPureIntro. split; first done. split.
    - now apply (inj (fmap Some)) in Hitems.
    - have Hcls := f_equal class_id Hrow.
      by rewrite !(proj1 (row_is_instance _ _ _)) in Hcls.
  Qed.
End Graph.

Section Interface.
  Context {Σ : gFunctors} {W O E H N V : Type}.
  Variable m : row_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable descriptor : H -> description -> iProp Σ.
  Variable null : H.
  Variable index : N -> Z -> Prop.
  Variable borrow : W -> option O -> V -> Prop.

  (* During construction the permission includes exclusive access to
     the actual slots and the initial strong reference. A public view
     can instead carry a read share. *)
  Variable access : bool -> H -> O -> description -> list (option O) -> iProp Σ.

  Definition type_spec (entry : binding Σ H (api_result O E)) :=
    (□ ∀ p d w, ⌜valid_description d ∧ names_valid m d⌝ -∗
      descriptor p d -∗ runtime w None -∗
      run entry p (unary_post runtime descriptor (create_type m) p d w))%I.

  Definition new_spec (entry : binding Σ H H) :=
    (□ ∀ p cls d w, ⌜registered m w cls d⌝ -∗ receiver p cls -∗ runtime w None -∗
      run entry p (λ q, receiver p cls ∗ ∃ out after,
        ⌜allocate_row m cls d w out after⌝ ∗ runtime after (pending_error out) ∗
        match out with
        | Returned x => ⌜q ≠ null⌝ ∗ access true q x d (vacant_fields d)
        | Raised _ => ⌜q = null⌝
        end))%I.

  Definition get_spec (entry : binding Σ (H * N) V) :=
    (□ ∀ private p i x d slots n item w err, ⌜index i n⌝ -∗
      ⌜at_index slots n = Some item⌝ -∗ access private p x d slots -∗ runtime w err -∗
      run entry (p,i) (λ v, ⌜borrow w item v⌝ ∗ access private p x d slots ∗ runtime w err))%I.

  Definition fill_spec (entry : binding Σ (H * N * H) unit) :=
    (□ ∀ p i q x d slots n item w err, ⌜index i n⌝ -∗ ⌜at_index slots n = Some None⌝ -∗
      access true p x d slots -∗ owned q item -∗ runtime w err -∗
      run entry (p,i,q) (λ _, ∃ updated after,
        ⌜write_field m x slots n item w updated after⌝ ∗
        access true p x d updated ∗ runtime after err))%I.

  Definition publish : iProp Σ :=
    (□ ∀ p x d items w err, access true p x d (Some <$> items) -∗ runtime w err -∗
       ⌜length items = arity d ∧ public_items m w x = Some (take (visible d) items)⌝ ∗
       owned p x ∗ access false p x d (Some <$> items) ∗ runtime w err)%I.

  (* The client may read the newly filled field immediately even if the
     sequence has other holes. No excursion through Python is required. *)
  Lemma fill_get put get p i q x d slots n item w err :
    index i n -> at_index slots n = Some None ->
    fill_spec put -∗ get_spec get -∗ access true p x d slots -∗ owned q item -∗ runtime w err -∗
    run put (p,i,q) (λ _, ∃ updated after, ⌜write_field m x slots n item w updated after⌝ ∗
      run get (p,i) (λ v, ⌜borrow after (Some item) v⌝ ∗
        access true p x d updated ∗ runtime after err)).
  Proof.
    iIntros (Hi Hhole) "#Hput #Hget Hx Hy Hw".
    iPoseProof ("Hput" $! p i q x d slots n item w err with "[//] [//] Hx Hy Hw") as "Hcall".
    iApply (run_wand with "Hcall"). iIntros (u) "H".
    iDestruct "H" as (updated after Hwrite) "[Hx Hw]".
    iExists updated, after. iSplit; first done.
    iApply ("Hget" $! true p i x d updated n (Some item) after err with "[//] [] Hx Hw").
    iPureIntro. exact (proj1 (write_once _ _ _ _ _ _ _ _ Hwrite)).
  Qed.
End Interface.
