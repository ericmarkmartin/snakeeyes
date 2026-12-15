From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Exception Errors State ExceptionStack ContextManager.
From SnakeEyes.Iris Require Import Ownership Reference Contract ContextManager.

(* Keys count frames from the outside. A suspended frame owns its own
   full map entry. The current entry travels with the runtime. This also
   distinguishes two recursive invocations handling the same instance. *)
Definition handlersΣ (E : Type) : gFunctors := #[ghost_mapΣ nat (handler_stack E)].

Section Depths.
  Context {E : Type}.
  Implicit Types (s : handler_stack E) (slots : list (option E)).

  Fixpoint handler_table slots : gmap nat (handler_stack E) :=
    match slots with
    | [] => ∅
    | local :: older => <[length older := Handlers local older]> (handler_table older)
    end.

  Lemma handler_table_fresh slots i :
    length slots <= i -> handler_table slots !! i = None.
  Proof.
    induction slots as [|x tail IH]; simpl; intros H.
    - apply lookup_empty.
    - rewrite lookup_insert_ne; [apply IH|]; lia.
  Qed.

  Lemma handler_table_suffix slots i s :
    handler_table slots !! i = Some s -> exists younger, slots = younger ++ handler_slots s.
  Proof.
    induction slots as [|x tail IH]; simpl.
    - rewrite lookup_empty. discriminate.
    - intros H. apply lookup_insert_Some in H as [[_ <-]|[_ H]].
      + by exists [].
      + destruct (IH H) as [rest ->]. by exists (x :: rest).
  Qed.
End Depths.

Section Frames.
  Context {E : Type} `{!ghost_mapG Σ nat (handler_stack E)}.
  Implicit Types (s t : handler_stack E) (local : option E) (η : gname).

  Definition frame_ticket η s : iProp Σ := (length (enclosing s) ↪[η] s)%I.
  Definition handler_control η s : iProp Σ :=
    (ghost_map_auth η 1 (handler_table (handler_slots s)) ∗ frame_ticket η s)%I.

  Lemma frame_distinct η s t :
    frame_ticket η s -∗ frame_ticket η t -∗ ⌜length (enclosing s) ≠ length (enclosing t)⌝.
  Proof. apply ghost_map_elem_ne. Qed.

  Lemma frame_suspended η s t :
    handler_control η s -∗ frame_ticket η t -∗
    ⌜∃ younger, enclosing s = younger ++ handler_slots t⌝.
  Proof.
    iIntros "[Hm Hs] Ht". iDestruct (frame_distinct with "Hs Ht") as %Hne.
    iDestruct (ghost_map_lookup with "Hm Ht") as %Hlookup.
    iPureIntro. simpl in Hlookup. rewrite lookup_insert_ne // in Hlookup.
    by eapply handler_table_suffix.
  Qed.

  Lemma new_control : ⊢ |==> ∃ η, handler_control η (Handlers None []).
  Proof.
    iMod (ghost_map_alloc_empty (K := nat) (V := handler_stack E)) as (η) "Hm".
    iMod (ghost_map_insert 0 (Handlers None []) with "Hm") as "[Hm Hs]"; first done.
    by iExists η; iFrame.
  Qed.

  Lemma push_control η s local :
    handler_control η s ==∗ handler_control η (push_frame local s) ∗ frame_ticket η s.
  Proof.
    iIntros "[Hm $]". iMod (ghost_map_insert (length (handler_slots s)) (push_frame local s)
      with "Hm") as "[Hm Hs]"; first by apply handler_table_fresh.
    by iFrame.
  Qed.

  Lemma edit_control η s local :
    handler_control η s ==∗ handler_control η (write_frame local s).
  Proof.
    iIntros "[Hm Hs]". iMod (ghost_map_update (write_frame local s) with "Hm Hs") as "[Hm Hs]".
    rewrite /handler_slots /= insert_insert_eq. by iFrame.
  Qed.

  Lemma pop_control η s local :
    handler_control η (push_frame local s) -∗ frame_ticket η s ==∗ handler_control η s.
  Proof.
    iIntros "[Hm Hs] $". iMod (ghost_map_delete with "Hm Hs") as "Hm".
    rewrite /push_frame /handler_slots /= delete_insert_id; first done.
    by apply (handler_table_fresh (handler_slots s)).
  Qed.
End Frames.

Section Threads.
  Context {E : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack E)}.
  Variable γ : object_names.
  Variable ex : E -> Id.
  Implicit Types (s : handler_stack E) (η : gname) (h : object_heap Id) (err local next : option E).
  Local Notation ref := (indicator_root γ ex).

  (* One logical root per nonempty occurrence, including duplicates.
     Tickets control restoration order, but the runtime holds all of the
     slots' roots, even while a frame is suspended. *)
  Definition thread_state η h s err : iProp Σ :=
    (graph_state γ ex h err ∗ handler_control η s ∗
      [∗ list] slot ∈ handler_slots s, ref slot)%I.

  Lemma start_thread h err :
    graph_state γ ex h err ==∗ ∃ η, thread_state η h (Handlers None []) err.
  Proof.
    iIntros "Hg". iMod new_control as (η) "Hc".
    iModIntro. iExists η. rewrite /thread_state /=. by iFrame.
  Qed.

  Lemma take_pending η h s err :
    thread_state η h s err ⊣⊢ ref err ∗ thread_state η h s None.
  Proof. rewrite /thread_state (indicator_transfer _ _ _ err) -assoc. done. Qed.

  Lemma swap_pending η h s err next :
    thread_state η h s err -∗ ref next -∗ thread_state η h s next ∗ ref err.
  Proof.
    rewrite (take_pending _ _ _ err) (take_pending _ _ _ next).
    iIntros "[$ Hs] Hnext". by iFrame.
  Qed.

  Lemma pending_root_live η h s e :
    thread_state η h s (Some e) -∗ ⌜live h (ex e)⌝.
  Proof. iIntros "[Hg _]". iApply (pending_live with "Hg"). Qed.

  Lemma handled_root_live η h s err e :
    Some e ∈ handler_slots s -> thread_state η h s err -∗ ⌜live h (ex e)⌝.
  Proof.
    iIntros (Hin) "(Hg & _ & Hrs)". iDestruct "Hg" as (roots) "[Hs _]".
    iDestruct (big_sepL_elem_of _ _ _ Hin with "Hrs") as "He".
    iApply (root_live with "Hs He").
  Qed.

  Lemma visible_root_live η h s err e :
    visible_handler s = Some e -> thread_state η h s err -∗ ⌜live h (ex e)⌝.
  Proof.
    intros Hvis. apply handled_root_live, list_elem_of_In, visible_member. done.
  Qed.

  Lemma copy_handled η h s err :
    thread_state η h s err ==∗ thread_state η h s err ∗ ref (visible_handler s).
  Proof.
    iIntros "H". destruct (visible_handler s) as [e|] eqn:Hvis; last by iFrame.
    iDestruct (visible_root_live _ _ _ _ _ Hvis with "H") as %Hlive.
    iDestruct "H" as "(Hg & Hc & Hr)".
    iMod (graph_acquire _ _ _ _ _ Hlive with "Hg") as "[Hg $]". by iFrame.
  Qed.

  Lemma reraise_handled η h s e :
    visible_handler s = Some e ->
    thread_state η h s None ==∗ thread_state η h s (Some e).
  Proof.
    iIntros (Hvis) "H". iMod (copy_handled with "H") as "[H He]".
    rewrite Hvis (take_pending _ _ _ (Some e)). by iFrame.
  Qed.

  Lemma push_handler η h s err local :
    thread_state η h s err -∗ ref local ==∗
    thread_state η h (push_frame local s) err ∗ frame_ticket η s.
  Proof.
    iIntros "(Hg & Hc & Hr) Hlocal".
    iMod (push_control _ _ local with "Hc") as "[Hc $]". iModIntro.
    rewrite /thread_state /handler_slots big_sepL_cons. by iFrame.
  Qed.

  Lemma enter_handler η h s e :
    thread_state η h s (Some e) ==∗
    thread_state η h (push_frame (Some e) s) None ∗ frame_ticket η s.
  Proof.
    rewrite (take_pending _ _ _ (Some e)).
    iIntros "[He H]". iApply (push_handler with "H He").
  Qed.

  Lemma swap_handler η h s err next :
    thread_state η h s err -∗ ref next ==∗
    thread_state η h (write_frame next s) err ∗ ref (local_handler s).
  Proof.
    rewrite /thread_state /handler_slots !big_sepL_cons.
    iIntros "(Hg & Hc & $ & Hr) Hnext".
    iMod (edit_control _ _ next with "Hc") as "Hc". by iFrame.
  Qed.

  Lemma pop_handler η h s err local :
    thread_state η h (push_frame local s) err -∗ frame_ticket η s ==∗
    thread_state η h s err ∗ ref local.
  Proof.
    rewrite /thread_state /handler_slots big_sepL_cons.
    iIntros "(Hg & Hc & $ & Hr) Hticket".
    iMod (pop_control with "Hc Hticket") as "Hc". by iFrame.
  Qed.

  (* Pending and handled are independent even when both denote the same
     instance. Open the root counter without losing the right to close
     the thread state. *)
  Lemma pending_handled_alias η h s e f :
    ex e = ex f -> Some f ∈ handler_slots s ->
    thread_state η h s (Some e) -∗
    ∃ roots, object_store γ h roots ∗ ⌜2 ≤ multiplicity (ex e) roots⌝ ∗
      (object_store γ h roots -∗ thread_state η h s (Some e)).
  Proof.
    iIntros (Halias Hin) "(Hg & Hc & Hr)". iDestruct "Hg" as (roots) "[Hs He]".
    iDestruct (big_sepL_elem_of_acc _ _ _ Hin with "Hr") as "[Hf Hrest]".
    iAssert (root γ (ex e)) with "[Hf]" as "Hf"; first by rewrite Halias.
    iDestruct (aliases_count with "Hs He Hf") as %Hcount.
    iExists roots. iFrame "Hs". iSplit; first done. iIntros "Hs".
    iFrame "Hc". iSplitL "He Hs"; first by iExists roots; iFrame.
    iApply "Hrest". by rewrite Halias.
  Qed.

  Lemma copy_exception_ref η h s err next :
    thread_state η h s err -∗ ref next ==∗
    thread_state η h s err ∗ ref next ∗ ref next.
  Proof.
    iIntros "(Hg & Hc & Hr) Hnext". destruct next as [e|]; last by iFrame.
    iDestruct "Hg" as (roots) "[Hs He]".
    iMod (root_duplicate with "Hs Hnext") as "(Hs & $ & $)".
    by iFrame.
  Qed.

  Lemma release_exception_ref η h s err local :
    thread_state η h s err -∗ ref local ==∗ thread_state η h s err.
  Proof.
    iIntros "(Hg & Hc & Hr) Hlocal". destruct local as [e|]; last by iFrame.
    iMod (graph_release with "Hg Hlocal") as "Hg". by iFrame.
  Qed.

  (* Install the replacement before returning the previous root to a
     release callback. Empty indicators bypass the callback entirely. *)
  Lemma replace_pending η h s err next
      (release : option E -> E -> object_heap Id -> object_heap Id -> Prop) :
    thread_state η h s err -∗ ref next -∗
    (∀ e, ⌜err = Some e⌝ -∗ root γ (ex e) -∗ thread_state η h s next ==∗
       ∃ after, ⌜release next e h after⌝ ∗ thread_state η after s next) ==∗
    ∃ after, ⌜clear_effect (release next) err h after⌝ ∗ thread_state η after s next.
  Proof.
    iIntros "H Hnext Hdrop". iDestruct (swap_pending with "H Hnext") as "[H Hold]".
    destruct err as [e|].
    - iApply ("Hdrop" $! e with "[//] Hold H").
    - iModIntro. iExists h. by iFrame.
  Qed.

  (* Run cleanup with a clear indicator and a new empty handler slot.
     The callback can reenter, change the graph, replace its own handler
     and leave an error. Return any displaced roots explicitly for
     reporting or release, without letting either replace the saved one. *)
  Lemma save_for_cleanup η h s err
      (post : object_heap Id -> option E -> option E -> iProp Σ) :
    thread_state η h s err -∗
    (thread_state η h (push_frame None s) None ==∗
      ∃ after local out, thread_state η after (push_frame local s) out ∗ post after local out) ==∗
    ∃ after local out, thread_state η after s err ∗
      ref local ∗ ref out ∗ post after local out.
  Proof.
    iIntros "H Hcall". iDestruct (take_pending with "H") as "[Hsaved H]".
    iMod (push_handler _ _ _ _ None with "H []") as "[H Ht]"; first done.
    iMod ("Hcall" with "H") as (after local out) "[H Hpost]".
    iMod (pop_handler with "H Ht") as "[H Hlocal]".
    iDestruct (swap_pending with "H Hsaved") as "[H Hout]".
    iModIntro. iExists after, local, out. by iFrame.
  Qed.

  (* Resolve a context manager's truth result after restoring the outer
     handler. On a false verdict the root moves directly back into the
     pending indicator. Suppression and replacement release it. *)
  Lemma finish_handler {A : Type} η h s original verdict :
    thread_state η h (push_frame (Some original) s) (pending_error verdict) -∗
    frame_ticket η s ==∗
    thread_state η h s (pending_error (@resolve_exception A E original verdict)).
  Proof.
    iIntros "H Ht". iMod (pop_handler with "H Ht") as "[(Hg & Hc & Hr) Ho]".
    iMod (finish_indicator (A:=A) _ _ _ _ _ with "Ho Hg") as "Hg". by iFrame.
  Qed.

  (* If the callback may explicitly edit the handled slot, save a
     distinct root for the original exception before giving it control. *)
  Lemma enter_editable_handler η h s e :
    thread_state η h s (Some e) ==∗
    thread_state η h (push_frame (Some e) s) None ∗
      frame_ticket η s ∗ root γ (ex e).
  Proof.
    iIntros "H". iMod (enter_handler with "H") as "[H $]".
    iMod (copy_handled with "H") as "[$ $]". done.
  Qed.

  Lemma finish_edited_handler {A : Type} η h s original local verdict :
    thread_state η h (push_frame local s) (pending_error verdict) -∗
    frame_ticket η s -∗ root γ (ex original) ==∗
    thread_state η h s (pending_error (@resolve_exception A E original verdict)) ∗ ref local.
  Proof.
    iIntros "H Ht Ho". iMod (pop_handler with "H Ht") as "[(Hg & Hc & Hr) $]".
    iMod (finish_indicator (A:=A) _ _ _ _ _ with "Ho Hg") as "Hg". by iFrame.
  Qed.
End Threads.

Section StateBridge.
  Context {E W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack E)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable model : state_model W Id E.
  Variable heap : W -> object_heap Id.
  Variable frames : W -> handler_stack E.
  Hypothesis laws : reflects_handlers model frames.
  Local Notation view := (exceptions (errors model)).
  Local Notation ex := (instance view).
  Local Notation ref := (indicator_root γ ex).

  Definition state_at w err := thread_state γ ex η (heap w) (frames w) err.

  Lemma get_handled_state w err :
    state_at w err ==∗ state_at w err ∗ ref (handled view w).
  Proof. rewrite (read_frames _ _ laws). apply copy_handled. Qed.

  (* This edit borrows the input. Its slot gets a separate root. The
     previous local instance is released only after the edit becomes
     visible, so reentrant code sees the updated stack. *)
  Lemma set_handled_state next w old mid err :
    put_handler model next w old mid -> heap mid = heap w ->
    state_at w err -∗ ref next -∗
    (∀ e, ⌜old = Some e⌝ -∗ root γ (ex e) -∗ state_at mid err ==∗
      ∃ after, ⌜release_handled model err e mid after⌝ ∗ state_at after err) ==∗
    ref next ∗ ∃ after, ⌜change_handler model next w err after⌝ ∗ state_at after err.
  Proof.
    iIntros (Hedit Hheap) "H Hnext Hdrop".
    destruct (edit_frames _ _ laws _ _ _ _ Hedit) as [-> Hframe].
    iMod (copy_exception_ref with "H Hnext") as "(H & $ & Hnew)".
    iMod (swap_handler with "H Hnew") as "[H Hold]".
    iAssert (state_at mid err) with "[H]" as "H"; first by rewrite /state_at Hheap Hframe.
    destruct (local_handler (frames w)) as [e|] eqn:Hlocal.
    - iMod ("Hdrop" $! e with "[//] Hold H") as (after Hrelease) "H".
      iModIntro. iExists after. iFrame. iPureIntro.
      apply (change_local _ _ laws). exists mid. by rewrite Hlocal.
    - iModIntro. iExists mid. iFrame. iPureIntro.
      apply (change_local _ _ laws). exists mid. by rewrite Hlocal.
  Qed.
End StateBridge.

Section CleanupExample.
  Context {E : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack E)}.
  Variable γ : object_names.
  Variable ex : E -> Id.

  (* A cleanup writes a strong edge, sets a local handler and raises the
     very same instance. Its two temporary roots are both relinquished.
     The graph edit survives and the caller's original pending error and
     entire handler stack are restored. No disjointness is assumed. *)
  Lemma cleanup_write_and_reraise η h s original temporary x d key :
    let updated := put_attribute d key (ex temporary) in
    let changed := <[x := Some updated]> h in
    thread_state γ ex η h s (Some original) -∗
    object_fact γ x 1 d -∗ root γ (ex temporary) ==∗
    thread_state γ ex η changed s (Some original) ∗ object_fact γ x 1 updated ∗
    ⌜live changed (ex original) ∧ live changed (ex temporary)⌝.
  Proof.
    iIntros (updated changed) "H Hx Htmp".
    iMod (save_for_cleanup γ ex η h s (Some original)
      (λ after local out, ⌜after = changed ∧ local = Some temporary ∧ out = Some temporary⌝ ∗
        object_fact γ x 1 updated)%I with "H [Hx Htmp]") as
      (after local out) "(H & Hlocal & Hout & %Heffect & Hx)".
    { iIntros "(Hg & Hc & Hr)". iDestruct "Hg" as (roots) "[Hs He]".
      iDestruct (root_live with "Hs Htmp") as %Hlive.
      iMod (object_put_attribute _ _ _ _ _ key _ Hlive with "Hs Hx") as "[Hs Hx]".
      iAssert (thread_state γ ex η changed (push_frame None s) None) with
        "[Hs He Hc Hr]" as "H"; first by iFrame.
      iMod (swap_handler _ _ _ _ _ _ (Some temporary) with "H Htmp") as "[H _]".
      iMod (reraise_handled _ _ _ _ (push_frame (Some temporary) s) temporary eq_refl with "H") as "H".
      iModIntro. iExists changed, (Some temporary), (Some temporary). by iFrame. }
    destruct Heffect as [-> [-> ->]].
    iMod (release_exception_ref with "H Hout") as "H".
    iMod (release_exception_ref with "H Hlocal") as "H".
    iDestruct (pending_root_live with "H") as %Hlive.
    iDestruct "H" as "(Hg & Hc & Hr)". iDestruct "Hg" as (roots) "[Hs He]".
    iDestruct (object_lookup with "Hs Hx") as %Hx.
    iDestruct (store_closed with "Hs") as %Hclosed.
    iModIntro. iFrame. iPureIntro. split; first done.
    eapply (attribute_live _ _ _ key); [exact Hclosed|exact Hx|].
    by rewrite /updated /= lookup_insert_eq.
  Qed.
End CleanupExample.
