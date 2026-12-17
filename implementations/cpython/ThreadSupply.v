From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePair NativeLocals
  NativeCells NativeSteps NativeInitialize NativePairWP NativeLend.
From SnakeEyes.Examples.CFunctions Require Import CallbackInstructions.
From SnakeEyes.CPython Require Import ExceptionCode NoArgsSteps VectorServices.

(* The same wrapper works against an imported thread pointer and
   against the generated load from CPython's TLS cell. *)
Definition thread_link c σ :=
  σ.(st_fntbl) !! get_at c = None ∨
  ∃ tls n, σ.(st_fntbl) !! get_at c = Some (impl__PyThreadState_GET tls) ∧
    has_layout_loc tls void* ∧
    stack_bytes tls (val_of_loc (thread_ptr c)) n σ.(st_heap).(hs_heap).

Lemma thread_link_grows c σ τ :
  τ.(st_fntbl) = σ.(st_fntbl) -> σ.(st_heap).(hs_heap) ⊆ τ.(st_heap).(hs_heap) ->
  thread_link c σ -> thread_link c τ.
Proof.
  unfold thread_link. intros Hft Hheap. rewrite Hft.
  intros [H|(tls & n & Hfn & Hl & Hb)]; first by left.
  right. exists tls,n. split; first done. split; first done. by eapply kept_bytes.
Qed.

Lemma thread_entry tls σ :
  let fn := impl__PyThreadState_GET tls in
  reduces (entry_code fn []) σ (to_rtstmt (entered_frame fn []) (return_parameter tls)) σ.
Proof.
  intros fn. apply goto_code.
  cbn [entered_frame rf_fn install subst_function f_code]. rewrite lookup_fmap. reflexivity.
Qed.

Section Steps.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable c : vector_sites.
  Variable pick : W -> Id -> option addr.
  Variable w : W.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation steps := (proceeds imports w None).
  Local Notation sites := (public_sites c).

  Lemma current_thread_steps K σ q τ :
    thread_link sites σ ->
    steps (plug K (of_val (val_of_loc (dispatch_thread c)))) σ q τ ->
    steps (plug K (invoke_c (get_at sites) [])) σ q τ.
  Proof.
    intros [Hfn|(tls & n & Hfn & Hl & Hb)] Hnext.
    - exact (DoImport _ _ _ K _ _ σ _ _ _ Hfn (current_effect ptr c pick w) Hnext).
    - pose (rf := entered_frame (impl__PyThreadState_GET tls) []).
      refine (DoEmpty _ _ _ K _ _ σ _ _ Hfn eq_refl eq_refl _).
      refine (DoStep _ _ _ K _ _ _ _ _ _ (thread_entry tls σ) _).
      refine (read_in _ _ _ (StmtCtx ReturnCtx rf :: K) tls (dispatch_thread c)
        n σ _ _ Hl Hb _).
      refine (DoStep _ _ _ K _ _ _ _ _ _
        (close_reduction rf (val_of_loc (dispatch_thread c)) σ σ _) Hnext).
      split; [constructor|done].
  Qed.

  (* Only the part of execution before the callback reads TLS.
     Both relay and public wrapper allocations preserve this input. *)
  Lemma thread_wrapper K fn self p σ a b hs d l ht :
    thread_link sites σ -> pair_storage fn self p σ a b hs ->
    local_pair (entry_state σ hs) d l p poison_ptr ht ->
    steps (plug K (start (wrapper_frame sites d l))) (entry_state σ ht)
      (plug (return_to sites d l K) (invoke_c (vector_at sites) (vector_values sites p)))
      (entry_state σ (initialized sites ht l)).
  Proof.
    intros Hlink [_ Hpair] Hlocal.
    have Hread : thread_link sites (entry_state σ ht).
    { refine (thread_link_grows _ σ (entry_state σ ht) eq_refl _ Hlink).
      trans hs.(hs_heap); first by eapply allocating_cells.
      exact (allocating_cells _ _ _ _ _ (proj2 (proj2 Hlocal))). }
    refine (DoStep _ _ _ K _ _ _ _ _ _ (wrapper_start sites d l (entry_state σ ht)) _).
    refine (current_thread_steps (save_thread sites d l :: K) _ _ _ Hread _).
    exact (wrapper_loaded _ _ _ _ _ (entry_state σ hs) _ _ _ Hlocal).
  Qed.
End Steps.
