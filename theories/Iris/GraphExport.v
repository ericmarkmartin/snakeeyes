From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit BufferExports BufferAccess
  BufferService.
From SnakeEyes.Iris Require Import Contract Methods Ownership Publication BufferExports BufferAccess
  GraphTransition GraphEdit EditUpdate Realization Transfer.
Local Open Scope Z_scope.

Section Registration.
  Context {W B K : Type} `{Countable Id, Countable T, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id), !ghost_mapG Σ T (export_view Id B)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Variable heap : W -> object_heap Id.
  Variable table : W -> gmap T (export_view Id B).
  Variable access : access_model W Id B K T Id.
  Local Notation view := (issued T Id B).
  Local Notation result := (api_result view Id).
  Local Notation arg := (Id * unit * unit)%type.
  Local Notation hold := (root γ).
  Local Notation row := (export_ticket γ κ).
  Local Notation active_table := (export_table κ).

  (* A unit argument hides the address of a local descriptor. All the
     operational authority resides in the exclusive export ticket. *)
  Definition local_cell (_ : unit) : iProp Σ := emp%I.
  Definition simple_flag (_ : unit) n := n = 0.
  Definition registered w err := (edit_state γ heap η w err ∗ active_table (table w))%I.

  Variable canonical : view -> Prop.
  Definition fields (_ : unit) (i : view) : iProp Σ := ⌜canonical i⌝%I.
  Local Notation lease := (active fields row tt).

  Variable get : Id -> W -> result * W.
  Local Notation opened := (opens heap table access canonical get).

  Definition opened_resources (r : result * W) :=
    (registered r.2 (pending r.1) ∗
      match r.1 with Returned i => lease i | Raised _ => local_cell tt end)%I.

  Definition get_entry : binding Σ arg result :=
    transfer (λ _ w, registered w None)
      (λ a w, opened_resources (get a.1.1 w)) (λ a w, (get a.1.1 w).1).

  Lemma realize_get :
    (forall x w, opened x w) -> realizable get_entry.
  Proof.
    intros Hopen. apply transfer_realizable. iIntros ([[x []] []] w) "[Hw Htable]".
    specialize (Hopen x w). unfold opens in Hopen. cbn [fst snd].
    destruct (get x w) as [[i|e] after]; cbn [fst snd] in Hopen.
    - destruct Hopen as (_ & Hg & Hfields & Hl & Hfresh & Hinsert).
      iMod (edit_update γ heap η w None after None None (Some (provider i))
        Hg I Hl with "Hw []") as "[Hw Howner]"; first done.
      iMod (register_export γ κ (table w) (ticket_id i) (registration i)
        Hfresh with "Htable Howner") as "[Htable Hticket]".
      iModIntro. unfold opened_resources, registered. cbn [fst snd pending].
      rewrite Hinsert. by iFrame.
    - destruct Hopen as (_ & Hg & Hl & Hsame).
      iMod (edit_update γ heap η w None after (Some e) None None Hg Hl I with "Hw []")
        as "[Hw _]"; first done.
      iModIntro. unfold opened_resources, registered. cbn [fst snd pending].
      rewrite Hsame. by iFrame.
  Qed.

  Lemma implement_get :
    (forall x w, opened x w) ->
    ⊢ acquire_spec access registered (logical_handle hold)
      simple_flag local_cell fields row get_entry.
  Proof.
    intros Hopen. iIntros "!>" (h [] [] x flags w ->) "[-> Hx] _ Hw".
    iApply (run_transfer _ _ _ (x,tt,tt) w with "Hw"). iIntros "[Hw Hpost]".
    iSplitL "Hx"; first by iFrame.
    iExists (get x w).2. iFrame. iPureIntro. exact (proj1 (Hopen x w)).
  Qed.

  Variable finish : view -> W -> option Id -> W.
  Local Notation closed := (closes heap table access canonical finish).

  Local Notation index := (view * W * option Id)%type.
  Definition close_entry : binding Σ unit unit :=
    transfer (λ _ (a : index), registered a.1.2 a.2 ∗ lease a.1.1)%I
      (λ _ a, registered (finish a.1.1 a.1.2 a.2) a.2) (λ _ _, tt).

  Lemma realize_close :
    (forall i w err, closed i w err) -> realizable close_entry.
  Proof.
    intros Hclose. apply transfer_realizable.
    iIntros ([] [[i w] err]) "[[Hw Htable] [%Hfield Hticket]]".
    iDestruct (ticket_registered with "Htable Hticket") as %Hrow.
    destruct (Hclose i w err Hfield Hrow) as [_ [Hg Hdelete]].
    iMod (retire_export with "Htable Hticket") as "[Htable Howner]".
    iMod (edit_consuming γ heap η w err (finish i w err) (provider i) Hg
      with "Hw Howner") as "Hw".
    iModIntro. unfold registered. cbn [fst snd]. rewrite Hdelete. by iFrame.
  Qed.

  Lemma implement_close :
    (forall i w err, closed i w err) ->
    ⊢ release_spec access registered local_cell fields row close_entry.
  Proof.
    intros Hclose. iIntros "!>" ([] i w err) "[%Hfield Hticket] [Hw Htable]".
    iDestruct (ticket_registered with "Htable Hticket") as %Hrow.
    iApply (run_transfer _ _ _ tt (i,w,err) with "[Hw Htable Hticket]"); first by iFrame.
    iIntros "Hw". iSplit; first done. iExists (finish i w err). iFrame.
    iPureIntro. exact (proj1 (Hclose i w err Hfield Hrow)).
  Qed.
End Registration.
