From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.

(* Each outstanding object-backed export has one registration and
   one exporter root. A ticket conveys no ownership of the bytes. *)
Definition exportsΣ (Ticket Id B : Type) `{Countable Ticket, Countable Id} : gFunctors :=
  #[objectsΣ Id; ghost_mapΣ Ticket (export_view Id B)].

Section Lifetime.
  Context {B : Type} `{Countable Ticket, Countable Id,
    !objectsG Σ Id, !ghost_mapG Σ Ticket (export_view Id B)}.
  Implicit Types (γ : object_names) (κ : gname) (h : object_heap Id) (roots : gmultiset Id)
    (m : gmap Ticket (export_view Id B)) (t u : Ticket) (view other : export_view Id B).

  Definition export_table κ m : iProp Σ := ghost_map_auth κ 1 m.
  Definition export_ticket γ κ t view : iProp Σ :=
    (t ↪[κ] view ∗ root γ (exporter view))%I.

  Lemma new_export_table : ⊢ |==> ∃ κ, export_table κ ∅.
  Proof. apply ghost_map_alloc_empty. Qed.

  Lemma ticket_registered γ κ m t view :
    export_table κ m -∗ export_ticket γ κ t view -∗ ⌜m !! t = Some view⌝.
  Proof. iIntros "Hm [Ht _]". iApply (ghost_map_lookup with "Hm Ht"). Qed.

  Lemma ticket_active γ κ m t view :
    export_table κ m -∗ export_ticket γ κ t view -∗ ⌜has_export m (exporter view)⌝.
  Proof.
    iIntros "Hm Ht". iDestruct (ticket_registered with "Hm Ht") as %Ht.
    iPureIntro. eapply export_present; eassumption.
  Qed.

  Lemma tickets_distinct γ κ t u view other :
    export_ticket γ κ t view -∗ export_ticket γ κ u other -∗ ⌜t ≠ u⌝.
  Proof. iIntros "[Ht _] [Hu _]". iApply (ghost_map_elem_ne with "Ht Hu"). Qed.

  Lemma exporter_live γ κ h roots t view :
    object_store γ h roots -∗ export_ticket γ κ t view -∗ ⌜live h (exporter view)⌝.
  Proof. iIntros "Hs [_ Hroot]". iApply (root_live with "Hs Hroot"). Qed.

  Lemma two_export_roots γ κ h roots t u view other :
    exporter view = exporter other ->
    object_store γ h roots -∗ export_ticket γ κ t view -∗ export_ticket γ κ u other -∗
    ⌜2 ≤ multiplicity (exporter view) roots⌝.
  Proof.
    iIntros (Hsame) "Hs [_ Ha] [_ Hb]". rewrite -Hsame.
    iApply (aliases_count with "Hs Ha Hb").
  Qed.

  Lemma register_export γ κ m t view :
    m !! t = None -> export_table κ m -∗ root γ (exporter view) ==∗
    export_table κ (<[t := view]> m) ∗ export_ticket γ κ t view.
  Proof.
    iIntros (Hfresh) "Hm Hr".
    iMod (ghost_map_insert t view with "Hm") as "[Hm Ht]"; first done.
    by iFrame.
  Qed.

  Lemma issue_export γ κ h roots m t view :
    m !! t = None -> live h (exporter view) ->
    object_store γ h roots -∗ export_table κ m ==∗
    object_store γ h (roots ⊎ {[+ exporter view +]}) ∗
    export_table κ (<[t := view]> m) ∗ export_ticket γ κ t view.
  Proof.
    iIntros (Hfresh Hlive) "Hs Hm".
    iMod (root_acquire _ _ _ _ Hlive with "Hs") as "[$ Hr]".
    iApply (register_export with "Hm Hr"). done.
  Qed.

  (* End the registration before releasing the exporter. The root
     remains available for the binding's chosen cleanup protocol. *)
  Lemma retire_export γ κ m t view :
    export_table κ m -∗ export_ticket γ κ t view ==∗
    export_table κ (delete t m) ∗ root γ (exporter view).
  Proof.
    iIntros "Hm [Ht $]". iApply (ghost_map_delete with "Hm Ht").
  Qed.

  Lemma retire_one_of_two γ κ h roots m t u view other :
    exporter view = exporter other ->
    object_store γ h roots -∗ export_table κ m -∗
    export_ticket γ κ t view -∗ export_ticket γ κ u other ==∗
    object_store γ h (roots ∖ {[+ exporter view +]}) ∗ export_table κ (delete t m) ∗
    export_ticket γ κ u other ∗ ⌜has_export (delete t m) (exporter view)⌝.
  Proof.
    iIntros (Hsame) "Hs Hm Ht Hu".
    iMod (retire_export with "Hm Ht") as "[Hm Hr]".
    iMod (root_release with "Hs Hr") as "Hs".
    iDestruct (ticket_active with "Hm Hu") as %Hactive.
    iModIntro. iFrame. by rewrite Hsame.
  Qed.

  Context {W E : Type}.
  Variable table : W -> gmap Ticket (export_view Id B).
  Variable unregister : Ticket -> export_view Id B -> W -> W -> Prop.
  Variable release : export_view Id B -> option E -> W -> W -> Prop.

  (* The continuation gets the intermediate table. It can reenter,
     install another export and return any binding-specific postcondition.
     It is responsible for discharging the transferred exporter root. *)
  Lemma retire_with_release γ κ t view err w mid (post : W -> iProp Σ) :
    unregister t view w mid -> table mid = delete t (table w) ->
    export_table κ (table w) -∗ export_ticket γ κ t view -∗
    (root γ (exporter view) -∗ export_table κ (table mid) ==∗
       ∃ after, export_table κ (table after) ∗ post after ∗ ⌜release view err mid after⌝) ==∗
    ∃ after, export_table κ (table after) ∗ post after ∗
      ⌜retire_effect table unregister release t view err w after⌝.
  Proof.
    iIntros (Hremove Hmid) "Hm Ht Hrelease".
    iDestruct (ticket_registered with "Hm Ht") as %Hview.
    iMod (retire_export with "Hm Ht") as "[Hm Hr]". rewrite -Hmid.
    iMod ("Hrelease" with "Hr Hm") as (after) "(Hm & Hpost & %Hreleased)".
    iModIntro. iExists after. iFrame. iPureIntro. split; first done. by exists mid.
  Qed.
End Lifetime.
