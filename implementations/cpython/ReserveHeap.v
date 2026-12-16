From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Errors.
From SnakeEyes.CAPI Require Import Unary Nullary Exception Errors.
From SnakeEyes.Examples.Errors Require Import Code.
From SnakeEyes.CPython Require Import Fields SizeDispatch Thread Raised GCTrackFrame GCTrack GCLinkFields
  NoMemoryCode NoMemoryGuard NoMemory NoMemoryApi ReserveState ReservePool.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.

  (* The pending field owns precisely the active instance at its
     recorded address. The free list owns only the remaining nodes. *)
  Definition error_owner p ex : iProp Σ := (⌜p = ex⌝ ∗ active_error d interp cls p)%I.
  Definition reserve_heap w err : iProp Σ :=
    (initialized_class e cls mt ∗ pending_ref error_owner t err ∗
     reserve_store c d t interp cls w)%I.

  Definition reserve_heap_with (G : iProp Σ) w err :=
    (initialized_class e cls mt ∗ pending_ref error_owner t err ∗
     reserve_store_with c d t interp cls w G)%I.

  Lemma reserve_pending_with G :
    ⊢ pending_access (reserve_heap_with G) error_owner t.
  Proof.
    iIntros "!>" (w old) "(Hclass & Hpending & Hpool)".
    iFrame "Hpending". iIntros (fresh) "Hpending". by iFrame.
  Qed.

  Lemma reserve_tls_with G w err :
    reserve_heap_with G w err -∗ thread_cell (thread_tls c) t ∗
      (thread_cell (thread_tls c) t -∗ reserve_heap_with G w err).
  Proof.
    iIntros "(Hclass & Hp & (Hb & Htls & Hfield) & Hrest)".
    iFrame "Htls". iIntros "Htls". iFrame "Hclass Hp". rewrite /reserve_store_with.
    by iFrame.
  Qed.

  Lemma reserve_links G G' w err :
    reserve_heap_with G w err -∗ (G -∗ G') -∗ reserve_heap_with G' w err.
  Proof.
    iIntros "(Hclass & Hp & Hctx & Hhead & Hnum & Hfree & Htype & Hcount &
      Htrace & Hgen & HG) Hnext".
    rewrite /reserve_heap_with /reserve_store_with.
    iFrame "Hclass Hp Hctx Hhead Hnum Hfree Htype Hcount Htrace Hgen". by iApply "Hnext".
  Qed.

  Lemma reserve_pending :
    ⊢ pending_access reserve_heap error_owner t.
  Proof.
    iIntros "!>" (w old) "(Hclass & Hpending & Hpool)".
    iFrame "Hpending". iIntros (fresh) "Hpending". by iFrame.
  Qed.

  Lemma reserve_class :
    ⊢ memory_class_access reserve_heap e.
  Proof.
    iIntros "!>" (w) "(Hclass & Hp & Hpool)".
    iExists cls, mt. iFrame "Hclass". iIntros "Hclass". by iFrame.
  Qed.

  Lemma reserve_tls w err :
    reserve_heap w err -∗ thread_cell (thread_tls c) t ∗
      (thread_cell (thread_tls c) t -∗ reserve_heap w err).
  Proof. exact (reserve_tls_with (gc_generation (young_head interp) (tracked_objects w)) w err). Qed.

  Lemma reserve_thread_access :
    ⊢ thread_access reserve_heap (thread_tls c) t.
  Proof.
    iIntros "!>" (w err) "Hw". by iApply (reserve_tls with "Hw").
  Qed.

  Definition recovered w := reserve_heap (consume_reserve w) (Some (selected_error interp w)).

  (* This result needs no semantic assumption about raising an
     exception. The free list, tracked objects and indicator all
     change according to the generated CPython definitions. *)
  Theorem wp_report_reserve_with helper xdec dec inc init w G G' :
    reporter e helper xdec dec -∗ reuse_code e c d inc init -∗
    reserve_transition c d t interp w G G' -∗ reserve_heap_with G w None -∗
    WP call_ptr helper t {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗
      reserve_heap_with G' (consume_reserve w) (Some (selected_error interp w)) }}.
  Proof.
    iIntros "(Hentry & Hset & Hxdec) Hcode Hstep (Hclass & Hpending & Hpool)".
    iApply (wp__PyErr_NoMemory with "Hentry").
    iExists cls, mt. iFrame "Hclass". iIntros "Hclass".
    iPoseProof (wp_get_memory_error_with with "Hcode Hstep Hpool") as "Hreserve".
    iApply (wp_wand with "Hreserve"). iIntros (v) "(-> & Hactive & Hpool)".
    iAssert (loc_in_bounds (selected_error interp w) 0) as "#Hp".
    { iDestruct "Hactive" as "[Htype _]". by iApply (field_bounds with "Htype"). }
    iExists (selected_error interp w). iSplit; first done. iFrame "Hp".
    iApply (install_memory (reserve_heap_with G') error_owner e with
      "Hset Hxdec [] Hp [$Hactive] [$Hclass $Hpending $Hpool]"); first iApply reserve_pending_with.
    done.
  Qed.

  Theorem wp_report_reserve helper xdec dec inc init w :
    reporter e helper xdec dec -∗ reserve_code e c d inc init -∗
    reserve_heap w None -∗ WP call_ptr helper t {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ recovered w }}.
  Proof.
    iIntros "Hreport (Hentries & (Href & Hinit & Htrack) & Hnew & Hinc) Hheap".
    iApply (wp_report_reserve_with _ _ _ _ _ w
      (gc_generation (young_head interp) (tracked_objects w))
      (gc_generation (young_head interp) (tracked_objects (consume_reserve w)))
      with "Hreport [$Hentries $Href $Hinit $Hnew $Hinc] [Htrack] Hheap").
    by iApply reserve_transition_append.
  Qed.

  Theorem wp_reserve_client client api helper xdec dec inc init w :
    fntbl_entry client (impl_client_no_memory api) -∗
    fntbl_entry api (impl_PyErr_NoMemory helper (get_thread c)) -∗
    reporter e helper xdec dec -∗ reserve_code e c d inc init -∗
    reserve_heap w None -∗ WP Call (Val client) [] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ recovered w }}.
  Proof.
    iIntros "Hclient Hapi Hreport #Hcode Hw".
    iPoseProof "Hcode" as "[(_ & _ & _ & #Hget) _]".
    iPoseProof (wp__PyThreadState_GET reserve_heap with "Hget []") as "#Hthread".
    { iApply reserve_thread_access. }
    iApply (wp_forward_nullary with "Hclient").
    iApply (wp_thread_forward with "Hapi Hthread Hw"). iIntros "Hw".
    by iApply (wp_report_reserve with "Hreport Hcode Hw").
  Qed.

  (* The only remaining model condition is pure. A chosen error
     semantics must allow the transition just computed above. *)
  Variable model : error_model reserve_world loc loc.
  Definition permits_recovery :=
    builtin_class model NoMemory = cls ∧
    ∀ w, raise_builtin model NoMemory w (Returned (selected_error interp w)) (consume_reserve w) ∧
      class_of (exceptions model) (consume_reserve w) (selected_error interp w) = cls.

  Lemma reserve_access inc init :
    permits_recovery -> reserve_code e c d inc init -∗ reporter_access model reserve_heap error_owner e t.
  Proof.
    iIntros (Hmodel) "#Hcode". iSplit; first iApply reserve_pending.
    iSplit; first iApply reserve_class.
    iIntros "!>" (w) "(Hclass & Hpending & Hpool)".
    iPoseProof (wp_get_memory_error with "Hcode Hpool") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Hactive & Hpool)".
    iExists (selected_error interp w), (selected_error interp w), (consume_reserve w).
    iSplit; first by iPureIntro; rewrite (proj1 Hmodel); split; [done|apply Hmodel].
    iSplit.
    { iDestruct "Hactive" as "[Htype _]". by iApply (field_bounds with "Htype"). }
    iFrame "Hactive Hclass Hpending Hpool". done.
  Qed.

  Theorem wp_reserve_client_api client api helper xdec dec inc init :
    permits_recovery ->
    fntbl_entry client (impl_client_no_memory api) -∗
    fntbl_entry api (impl_PyErr_NoMemory helper (get_thread c)) -∗
    reporter e helper xdec dec -∗ reserve_code e c d inc init -∗
    builtin_spec model reserve_heap NoMemory client.
  Proof.
    iIntros (Hmodel) "Hclient Hapi Hreport #Hcode".
    iPoseProof "Hcode" as "[(_ & _ & _ & #Hget) _]".
    iPoseProof (reserve_access _ _ Hmodel with "Hcode") as "Haccess".
    iApply (wp_no_memory_client with "Hclient Hapi Hget [] Hreport Haccess").
    iApply reserve_thread_access.
  Qed.
End Reserve.
