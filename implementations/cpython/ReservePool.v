From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Fields SizeDispatch ReferenceCode Increment CFunctionHeap
  GCReference GCInterpreter GCTrackFrame GCTrack GCLinkFields NoMemoryGuard NoMemory
  ReserveFields ReserveState ReserveCells ReserveSingleton ReservePop.

Local Open Scope list_scope.

Record reserve_world := ReserveWorld {
  free_errors : list loc;
  tracked_objects : list loc;
}.

Definition first_free (items : list loc) := match items with [] => NULL_loc | p :: _ => p end.
Definition selected_error interp w :=
  match free_errors w with [] => last_resort interp | p :: _ => p end.

Definition consume_reserve w :=
  match free_errors w with
  | [] => w
  | p :: rest => ReserveWorld rest (tracked_objects w ++ [p])
  end.

Section Pool.
  Context `{!refinedcG Σ}.

  (* A free exception borrows its dict field for the link to the
     following object. Every node retains its original class. *)
  Fixpoint free_chain cls (items : list loc) : iProp Σ :=
    match items with
    | [] => emp%I
    | p :: rest => (object_type p cls ∗ reserve_node p (first_free rest) ∗ free_chain cls rest)%I
    end.

  Definition reserve_store_with c d t interp cls w (G : iProp Σ) : iProp Σ :=
    let state := exception_state interp in
    let head := young_head interp in
    let items := free_errors w in
    (reserve_thread c t interp ∗ pointer_word (reserve_head state) (first_free items) ∗
      signed_cell (reserve_count state) (Z.of_nat (length items)) ∗ free_chain cls items ∗
      object_type (last_resort interp) cls ∗ low_count (last_resort interp) (max_int u32) ∗
      tracer_disabled (reserve_runtime d) ∗ generation_field interp head ∗
      G)%I.

  Definition reserve_store c d t interp cls w :=
    reserve_store_with c d t interp cls w (gc_generation (young_head interp) (tracked_objects w)).

  Definition active_error d interp cls p : iProp Σ :=
    (object_type p cls ∗
      ((⌜p = last_resort interp⌝ ∗ low_count p (max_int u32)) ∨
        reused_exception (reserve_runtime d) p))%I.

  Definition reserve_code e c d inc init : iProp Σ :=
    (reserve_entries e c d ∗ recycling_entries c d init ∗
      fntbl_entry (reserve_retain d) (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  Lemma share_error_type p cls :
    object_type p cls -∗ object_type p cls ∗ object_type p cls.
  Proof.
    iIntros "(#Hb & %Hlayout & Hptr)".
    iDestruct "Hptr" as (q) "[Hleft Hright]".
    iSplitL "Hleft"; iFrame "Hb"; iSplit; try done; iExists (q/2)%Qp; done.
  Qed.

  Definition reuse_code e c d inc init : iProp Σ :=
    (reserve_entries e c d ∗ reuse_entries d init ∗
      fntbl_entry (reserve_retain d) (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  (* The singleton case leaves the links alone. Only a popped reserve
     node needs a call to the tracking helper. *)
  Definition reserve_transition c d t interp w (G G' : iProp Σ) :=
    (G -∗ match free_errors w with
      | [] => G'
      | p :: _ => reserve_append c d t interp (young_head interp) p G'
      end)%I.

  Lemma reserve_transition_append c d t interp w :
    track_entries c (reserve_track d) -∗
    reserve_transition c d t interp w (gc_generation (young_head interp) (tracked_objects w))
      (gc_generation (young_head interp) (tracked_objects (consume_reserve w))).
  Proof.
    destruct w as [[|p rest] objects]; first by iIntros "_ $".
    iIntros "Htrack Hlist Hctx Hfresh".
    by iApply (wp_track_append with "Htrack Hctx Hlist Hfresh").
  Qed.

  Theorem wp_get_memory_error_with e c d inc init t interp cls w G G' :
    reuse_code e c d inc init -∗ reserve_transition c d t interp w G G' -∗
    reserve_store_with c d t interp cls w G -∗
    WP reserve_call e {{ r, ⌜r = val_of_loc (selected_error interp w)⌝ ∗
       active_error d interp cls (selected_error interp w) ∗
       reserve_store_with c d t interp cls (consume_reserve w) G' }}.
  Proof.
    iIntros "(Hentries & Hpop & Hnew & Hinc) Hstep
      (Hthread & Hhead & Hnum & Hfree & Htype & Hcount & Htrace & Hgen & Hobjects)".
    iPoseProof ("Hstep" with "Hobjects") as "Hobjects".
    destruct w as [[|p rest] objects].
    - iPoseProof (wp_reserve_empty with "Hentries Hnew Hinc Hthread Hhead Hcount") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Hthread & Hhead & Hcount)".
      iDestruct (split_saturation with "Hcount") as "[Hcount Hshare]".
      iDestruct (share_error_type with "Htype") as "[Htype Hcls]".
      iSplit; first done. iSplitL "Hcls Hshare".
      { iSplitL "Hcls"; first done. iLeft. by iFrame. }
      by iFrame.
    - iDestruct "Hfree" as "(Hcls & Hnode & Hfree)".
      have Hpos : (1 ≤ Z.of_nat (length (p :: rest)))%Z by rewrite length_cons; lia.
      iPoseProof (wp_reserve_pop_with _ _ _ _ _ _ _ _ _ _ _ Hpos with
        "Hentries Hpop Hthread Hhead Hnum Hnode Htrace Hgen Hobjects") as "Hcall".
      iApply (wp_wand with "Hcall").
      iIntros (r) "(-> & Hthread & Hhead & Hnum & Hactive & Htrace & Hgen & Hobjects)".
      have Hlen : (Z.of_nat (length (p :: rest)) - 1)%Z = Z.of_nat (length rest)
        by rewrite length_cons; lia.
      iEval (rewrite Hlen) in "Hnum".
      iSplit; first done. iSplitL "Hcls Hactive".
      { iSplitL "Hcls"; first done. by iRight. }
      by iFrame.
  Qed.

  Theorem wp_get_memory_error e c d inc init t interp cls w :
    reserve_code e c d inc init -∗ reserve_store c d t interp cls w -∗
    WP reserve_call e {{ r, ⌜r = val_of_loc (selected_error interp w)⌝ ∗
       active_error d interp cls (selected_error interp w) ∗
       reserve_store c d t interp cls (consume_reserve w) }}.
  Proof.
    iIntros "(Hentries & (Href & Hinit & Htrack) & Hnew & Hinc) Hstore".
    iApply (wp_get_memory_error_with with "[$Hentries $Href $Hinit $Hnew $Hinc] [Htrack] Hstore").
    by iApply reserve_transition_append.
  Qed.
End Pool.
