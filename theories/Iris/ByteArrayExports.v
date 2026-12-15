From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage StringMutation
  BufferExports ByteArrayExports ExportResize.
From SnakeEyes.Iris Require Import Ownership Allocation Contract BufferExports StringMutation.

Definition byteArraysΣ (Ticket Id B : Type) `{Countable Ticket, Countable Id} : gFunctors :=
  #[exportsΣ Ticket Id B; ghost_mapΣ Id (B * cells)].

Section Storage.
  Context {B : Type} `{Countable Ticket, Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ Ticket (export_view Id B), !ghost_mapG Σ Id (B * cells)}.
  Implicit Types (γ : object_names) (η κ : gname) (s : byte_state Ticket Id B)
    (x : Id) (t u : Ticket) (key : B) (data : cells) (view other : export_view Id B).

  (* The map of current contents and the map of active exports are
     separate resources. Only a full byte_fact permits mutation. *)
  Definition byte_store η κ s : iProp Σ :=
    (ghost_map_auth η 1 (byte_arrays s) ∗ export_table κ (active_exports s) ∗
      ⌜valid_byte_state s⌝)%I.

  Definition byte_fact η x (q : Qp) key data : iProp Σ :=
    (x ↪[η]{#q} (key, data))%I.

  Global Instance byte_fractional η x key data :
    Fractional (λ q, byte_fact η x q key data).
  Proof. unfold byte_fact. apply _. Qed.

  Global Instance byte_as_fractional η x q key data :
    AsFractional (byte_fact η x q key data) (λ p, byte_fact η x p key data) q.
  Proof. split; [done|apply _]. Qed.

  Lemma new_byte_store :
    ⊢ |==> ∃ η κ, byte_store η κ (ByteState ∅ ∅).
  Proof.
    iMod (ghost_map_alloc_empty (K := Id) (V := B * cells)%type) as (η) "Hm".
    iMod (new_export_table (Ticket:=Ticket) (Id:=Id) (B:=B)) as (κ) "Hviews".
    iModIntro. iExists η, κ. iFrame. iPureIntro. split; intros; discriminate.
  Qed.

  Lemma byte_lookup η κ s x q key data :
    byte_store η κ s -∗ byte_fact η x q key data -∗
    ⌜byte_arrays s !! x = Some (key, data)⌝.
  Proof. iIntros "[Hm _] Hx". iApply (ghost_map_lookup with "Hm Hx"). Qed.

  Lemma byte_reader_excludes_writer η x key data q other_key other_data :
    byte_fact η x q key data -∗ byte_fact η x 1 other_key other_data -∗ False.
  Proof.
    iIntros "Hread Hwrite". iDestruct (ghost_map_elem_ne with "Hwrite Hread") as %Hne. done.
  Qed.

  Lemma register_array η κ s x key data :
    byte_arrays s !! x = None -> byte_cells data -> byte_store η κ s ==∗
    byte_store η κ (store_bytes s x key data) ∗ byte_fact η x 1 key data.
  Proof.
    iIntros (Hfresh Hdata) "(Hm & Hviews & %Hvalid)".
    iMod (ghost_map_insert x (key, data) with "Hm") as "[Hm $]"; first done.
    iModIntro. iFrame. iPureIntro. apply store_valid; [done|done|].
    left. intros (t & view & Ht & <-).
    destruct (proj2 Hvalid _ _ Ht) as (old & Hold & _). congruence.
  Qed.

  Lemma open_array γ η κ s h roots t x q key data writable required :
    active_exports s !! t = None -> live h x ->
    (required = true -> writable = true) ->
    let view := full_view x key data writable in
    object_store γ h roots -∗ byte_store η κ s -∗ byte_fact η x q key data ==∗
    object_store γ h (roots ⊎ {[+ x +]}) ∗ byte_store η κ (add_export s t view) ∗
      byte_fact η x q key data ∗ export_ticket γ κ t view ∗ ⌜allows_request required view⌝.
  Proof.
    iIntros (Hfresh Hlive Hwrite v) "Hs Hbytes Hx".
    iDestruct (byte_lookup with "Hbytes Hx") as %Hx.
    iDestruct "Hbytes" as "(Hm & Hviews & %Hvalid)".
    iMod (issue_export _ _ _ _ _ _ v Hfresh Hlive with "Hs Hviews") as "($ & Hviews & $)".
    iModIntro. iFrame. iPureIntro. split.
    - apply add_export_valid; first done. by exists data.
    - split; last done. simpl. lia.
  Qed.

  Lemma close_array γ η κ s t view :
    byte_store η κ s -∗ export_ticket γ κ t view ==∗
    byte_store η κ (remove_export s t) ∗ root γ (exporter view).
  Proof.
    iIntros "(Hm & Hviews & %Hvalid) Hticket".
    iMod (retire_export with "Hviews Hticket") as "[Hviews $]".
    iModIntro. iFrame. iPureIntro. by apply remove_export_valid.
  Qed.

  Lemma ticket_layout γ η κ s t view :
    byte_store η κ s -∗ export_ticket γ κ t view -∗
    ⌜fits_array s view ∧ has_export (active_exports s) (exporter view)⌝.
  Proof.
    iIntros "(_ & Hviews & %Hvalid) Hticket".
    iDestruct (ticket_registered with "Hviews Hticket") as %Hrow.
    iPureIntro. split; [eapply (proj2 Hvalid)|eapply export_present]; eassumption.
  Qed.

  Lemma alias_layout γ η κ s t u view other :
    exporter view = exporter other ->
    byte_store η κ s -∗ export_ticket γ κ t view -∗ export_ticket γ κ u other -∗
    ⌜storage_id view = storage_id other ∧ export_length view = export_length other⌝.
  Proof.
    iIntros (Hsame) "(_ & Hviews & %Hvalid) Ht Hu".
    iDestruct (ticket_registered with "Hviews Ht") as %Ht.
    iDestruct (ticket_registered with "Hviews Hu") as %Hu.
    iPureIntro. eapply same_owner_layout; eassumption.
  Qed.

  Lemma read_exported_byte γ η κ s t view q data index c :
    at_index data index = Some (Some c) ->
    byte_store η κ s -∗ export_ticket γ κ t view -∗
    byte_fact η (exporter view) q (storage_id view) data -∗
    ⌜(0 <= c < 256)%Z ∧ export_length view = Z.of_nat (length data)⌝.
  Proof.
    iIntros (Hi) "Hs Hticket Hdata".
    iDestruct (byte_lookup with "Hs Hdata") as %Hrow.
    iDestruct "Hs" as "(_ & Hviews & %Hvalid)".
    iDestruct (ticket_registered with "Hviews Hticket") as %Ht.
    iPureIntro. split.
    - apply (proj1 Hvalid _ _ _ Hrow). by eapply index_member.
    - symmetry. exact (proj2 (layout_pinned _ _ _ _ _ Hvalid Ht Hrow)).
  Qed.

  Lemma write_exported_byte γ η κ s t view data index old c :
    export_writable view = true -> at_index data index = Some old -> (0 <= c < 256)%Z ->
    let changed := replace_at data index (Some c) in
    let after := store_bytes s (exporter view) (storage_id view) changed in
    byte_store η κ s -∗ export_ticket γ κ t view -∗
    byte_fact η (exporter view) 1 (storage_id view) data ==∗
    byte_store η κ after ∗ export_ticket γ κ t view ∗
    byte_fact η (exporter view) 1 (storage_id view) changed ∗
      ⌜at_index changed index = Some (Some c)⌝.
  Proof.
    iIntros (_ Hindex Hbyte changed after) "Hs $ Hdata".
    iDestruct (byte_lookup with "Hs Hdata") as %Hrow.
    iDestruct "Hs" as "(Hm & Hviews & %Hvalid)".
    iMod (ghost_map_update (storage_id view, changed) with "Hm Hdata") as "[Hm $]".
    iModIntro. iFrame. iPureIntro. split; last by eapply replacement_visible.
    apply store_valid; first done.
    - apply byte_cells_write; last done. by eapply (proj1 Hvalid).
    - right. exists data. split; first done. by eapply replace_at_length.
  Qed.

  (* The runtime supplies the successful storage change. This rule
     accounts for its logical effect, including uninitialized growth. *)
  Lemma commit_resize η κ s x key data n next :
    (0 <= n)%Z -> n ≠ Z.of_nat (length data) -> ~has_export (active_exports s) x ->
    let updated := resized data n in
    byte_store η κ s -∗ byte_fact η x 1 key data ==∗
    byte_store η κ (store_bytes s x next updated) ∗ byte_fact η x 1 next updated ∗
    ⌜Z.of_nat (length updated) = n⌝.
  Proof.
    iIntros (Hn _ Hnone updated) "Hs Hdata".
    iDestruct (byte_lookup with "Hs Hdata") as %Hrow.
    iDestruct "Hs" as "(Hm & Hviews & %Hvalid)".
    iMod (ghost_map_update (next, updated) with "Hm Hdata") as "[Hm $]".
    iModIntro. iFrame. iPureIntro. split; last by apply resized_length.
    apply store_valid; [done| |by left]. apply byte_cells_resize. by eapply (proj1 Hvalid).
  Qed.
End Storage.

Section Client.
  Context {B W E Handle V : Type} `{Countable Ticket, Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ Ticket (export_view Id B), !ghost_mapG Σ Id (B * cells)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Variable model : mutation_model W Id E.
  Variable project : W -> byte_state Ticket Id B.
  Hypothesis laws : reflects_arrays model project.
  Variable rest : W -> option E -> iProp Σ.
  Variable handle : Handle -> Id -> cells -> iProp Σ.
  Variable index : V -> Z -> Prop.

  Definition byte_runtime w err : iProp Σ :=
    (byte_store η κ (project w) ∗ rest w err)%I.

  (* Frame an existing ticket across the actual resize contract. Even
     after error handling the caller recovers the layout of the view. *)
  Lemma run_guarded_resize entry t view p v old n w :
    index v n -> (0 <= n)%Z -> storage_view model MutableBytes w (exporter view) old ->
    resize_spec model byte_runtime handle index MutableBytes entry -∗
    export_ticket γ κ t view -∗ handle p (exporter view) old -∗ byte_runtime w None -∗
    run entry (p,v) (λ out, export_ticket γ κ t view ∗ handle p (exporter view) old ∗
      ∃ after, byte_runtime after (pending_error out) ∗ ⌜fits_array (project after) view⌝ ∗
      ⌜export_length view = Z.of_nat (length old) ∧
        guarded model (exporter view) old n w out after⌝)%I.
  Proof.
    iIntros (Hidx Hn Hv) "#Hapi Hticket Hp Hw".
    iAssert ⌜valid_byte_state (project w) ∧ active_exports (project w) !! t = Some view⌝%I
      as %[Hvalid Hticket].
    { iDestruct "Hw" as "[(_ & Hviews & %Hvalid) _]".
      iDestruct (ticket_registered with "Hviews Hticket") as %Hrow. done. }
    iPoseProof ("Hapi" $! p v (exporter view) old n w with "[//] [] [//] Hp Hw") as "H";
      first by iPureIntro.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (y data after Hresize) "[Hp Hw]".
    have Hsize := export_extent model project laws _ _ _ _ Hvalid Hticket Hv.
    destruct (guarded_from_ticket model project laws w t view old n y data out after
      Hvalid Hticket Hv Hn Hresize) as [-> [-> Hout]].
    iAssert ⌜fits_array (project after) view⌝%I as %Hfits.
    { iDestruct "Hw" as "[Hs _]".
      iDestruct (ticket_layout with "Hs Hticket") as %[Hfits _]. done. }
    iFrame "Hticket Hp". iExists after. by iFrame.
  Qed.

  Lemma run_exported_resize entry t view p v old n w :
    index v n -> (0 <= n)%Z -> storage_view model MutableBytes w (exporter view) old ->
    resize_spec model byte_runtime handle index MutableBytes entry -∗
    export_ticket γ κ t view -∗ handle p (exporter view) old -∗ byte_runtime w None -∗
    run entry (p,v) (λ out, export_ticket γ κ t view ∗ handle p (exporter view) old ∗
      ∃ after, byte_runtime after (pending_error out) ∗ ⌜fits_array (project after) view⌝ ∗
      ⌜if Z.eqb n (export_length view) then out = Returned tt ∧ after = w
        else retained model ActiveExport w out after⌝)%I.
  Proof.
    iIntros (Hidx Hn Hv) "Hapi Hticket Hp Hw".
    iPoseProof (run_guarded_resize entry t view p v old n w Hidx Hn Hv
      with "Hapi Hticket Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "($ & $ & H)".
    iDestruct "H" as (after) "(Hw & %Hfit & %Hcheck)".
    iExists after. iFrame. iPureIntro. destruct Hcheck as [-> [_ Hresult]]. done.
  Qed.
End Client.

(* Two aliases of a single byte. A read-only view sees writes made via
   the writable view and continues to pin the layout after that view
   closes. Once both have closed a successful resize can move storage. *)
Example exported_bytearray_lifecycle `{!objectsG Σ nat,
    !ghost_mapG Σ nat (export_view nat nat), !ghost_mapG Σ nat (nat * cells)} :
  ⊢ |==> ∃ γ η κ h roots s,
    object_store γ h roots ∗ root γ 1 ∗ byte_store η κ (s : byte_state nat nat nat) ∗
    byte_fact η 1 1 8 [Some 42%Z; None] ∗
    ⌜live h 1 ∧ ~has_export (active_exports s) 1⌝.
Proof.
  iMod (new_interpreter_class 0) as (γ) "[Hs Hcls]".
  iDestruct (initial_class_fact with "Hs Hcls") as %Hcls.
  iMod (allocate_initialized _ _ _ 1 0 Ordinary with "Hs") as "[Hs Hobj]"; [done|done|done|].
  iDestruct (object_lookup with "Hs Hobj") as %Hobj.
  iMod (root_acquire _ _ _ 1 with "Hs") as "[Hs Hcaller]"; first by eexists.
  iMod (new_byte_store (Ticket:=nat) (Id:=nat) (B:=nat)) as (η κ) "Hbytes".
  iMod (register_array _ _ _ 1 7 [Some 0%Z] with "Hbytes") as "[Hbytes Hdata]"; first done.
  { intros c Hc. rewrite elem_of_cons elem_of_nil in Hc. destruct Hc as [[= ->]|[]]. lia. }
  iMod (open_array _ _ _ _ _ _ 10 1 1 7 [Some 0%Z] true true with "Hs Hbytes Hdata")
    as "(Hs & Hbytes & Hdata & Hw & _)"; [done|by eexists|done|].
  iMod (open_array _ _ _ _ _ _ 11 1 1 7 [Some 0%Z] false false with "Hs Hbytes Hdata")
    as "(Hs & Hbytes & Hdata & Hr & _)"; [done|by eexists|done|].
  iMod (write_exported_byte _ _ _ _ _ _ _ 0%Z (Some 0%Z) 42%Z with "Hbytes Hw Hdata")
    as "(Hbytes & Hw & Hdata & %Hwrite)"; [done|done|lia|].
  iDestruct (read_exported_byte _ _ _ _ _ _ _ _ 0%Z 42%Z Hwrite with "Hbytes Hr Hdata")
    as %Hread.
  iMod (close_array with "Hbytes Hw") as "[Hbytes Hroot]".
  iMod (root_release with "Hs Hroot") as "Hs".
  iDestruct (ticket_layout with "Hbytes Hr") as %[_ Hstill].
  iMod (close_array with "Hbytes Hr") as "[Hbytes Hroot]".
  iMod (root_release with "Hs Hroot") as "Hs".
  iMod (commit_resize _ _ _ 1 7 _ 2%Z 8 with "Hbytes Hdata")
    as "(Hbytes & Hdata & _)"; [lia|done| |].
  { intros (u & view & Hu & _). simpl in Hu.
    rewrite !lookup_delete_Some !lookup_insert_Some lookup_empty in Hu. naive_solver. }
  iDestruct (root_live with "Hs Hcaller") as %Hlive.
  iModIntro. iExists γ, η, κ, _, _, _. iFrame "Hs Hcaller Hbytes Hdata".
  iPureIntro. split; first done. intros (u & view & Hu & _). simpl in Hu.
  rewrite !lookup_delete_Some !lookup_insert_Some lookup_empty in Hu. naive_solver.
Qed.
