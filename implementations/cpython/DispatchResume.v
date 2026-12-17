From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativeSteps NativeWrite
  NativeArguments NativeInitialize NativePairWP NativeReturn NativeActivation NativeReply
  NativeCapacity NativeFraming NativeAvailability.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage
  DispatchLabels DispatchArguments ReplyService ReplyCall.

Section Return.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable c : vector_sites.
  Variable lookup_slot : W -> Id -> option addr.
  Variable d : dispatch_slots.
  Variable x : Id.
  Local Notation p := (address_of ptr x).
  Variable K : context.
  Local Notation imports := (vector_service ptr c lookup_slot).

  (* The direct route stores the actual result and loads the checker
     arguments before the call. Its return continuation is available
     even if the checker leaves fresh, retired allocation records. *)
  Theorem dispatcher_saved a w r σ φ v :
    dispatch_layout d ->
    dispatch_reply c p d (Some a) φ v σ ->
    ∃ mid, return_change σ mid ∧ heap_state_invariant mid.(st_heap) ∧
      proceeds imports w (pending r)
        (plug (ds_receive c d K) (of_val (exit_value ptr r))) σ
        (plug (ds_return c d K) (invoke_c (check_at c) (check_values c p (exit_value ptr r)))) mid ∧
      ∀ h, extends_heap mid.(st_heap) h ->
        after_release (dispatch_frame c d) φ v (entry_state mid h).
  Proof.
    intros Hl [Hpoison [Hkind Hstore]].
    have Hv : has_layout_val (exit_value ptr r) void* by destruct r; apply val_of_loc_n_length.
    destruct (Hstore _ Hv) as (Ha & Hreply & Hinv & Hresume).
    pose (mid := updated (ds_reply d) poison_ptr (exit_value ptr r) σ).
    exists mid. split; first by apply store_change; [rewrite Hv|done|done].
    split; first done. split; last done.
    have Hlayout := Hl. destruct Hlayout as (_ & _ & _ & _ & _ & Hr & _).
    refine (write_in _ _ _ K (dispatch_frame c d) PtrOp (ds_reply d) poison_ptr
      (exit_value ptr r) (ds_check c d) σ _ _ Hr eq_refl Hv Hpoison _).
    refine (load_arguments _ _ _ (ds_return c d K) (check_at c) mid _ _ _ _
      (check_arguments ptr c p d _ r Hl Ha Hreply) _). apply AtRest.
  Qed.
End Return.

Section Invocation.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable c : vector_sites.
  Variable pick : W -> Id -> option addr.
  Variable fallback : positional (W * state) Id Id.
  Local Notation imports := (vector_service ptr c pick).
  Local Notation native := (native_with_fallback ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Local Notation body e := (body_run p (inr (Running e))).
  Local Notation thru := (proceeds_run choose python ptr launch imports fallback).

  Lemma run_dispatch_return d x K slot w r σ φ v :
    dispatch_layout d -> reply_link c σ -> (∀ y, pick w y ≠ Some (check_at c)) ->
    test_ready ptr c r σ -> capacity σ (checker_space c σ) ->
    dispatch_reply c (address_of ptr x) d slot φ v σ ->
    ∃ τ, return_change σ τ ∧ φ v τ ∧
      ∀ out after, body (plug K (of_val (exit_value ptr r))) ((w,τ),pending r) out after ->
      body (plug (ds_resume c d K slot) (of_val (exit_value ptr r))) ((w,σ),pending r) out after.
  Proof.
    intros Hl Hlink Hsep Htest Hroom Hreturn. destruct slot as [a|].
    - destruct (dispatcher_saved ptr c pick d x K a w r σ _ _ Hl Hreturn)
        as (mid & Hchange & Hvalid & Hprefix & Hresume).
      have Htable := return_table _ _ Hchange.
      unfold reply_link in Hlink. unfold checker_space in Hroom. rewrite -Htable in Hlink,Hroom.
      destruct (run_check choose python ptr launch c pick fallback (ds_return c d K) x r w mid
        Hlink Hsep Hvalid (test_after _ _ _ _ _ Hchange Htest) (return_capacity _ _ _ Hchange Hroom))
        as (h & Hmore & Hsame & Hcheck).
      destruct (Hresume h Hmore) as (τ & Hfree & Hpost). exists τ.
      split; first exact (return_trans _ _ _ Hchange
        (return_trans _ _ _ (helper_change _ _ Hmore Hsame) (release_change _ _ _ Hfree))).
      split; first done. intros out after Hafter. apply (thru _ _ _ _ _ _ _ _ Hprefix).
      apply Hcheck. by apply (run_reduction choose python ptr launch imports fallback K
        _ _ _ _ _ _ _ _ (close_reduction _ (exit_value ptr r) _ _ Hfree)).
    - destruct Hreturn as (τ & Hfree & Hpost). exists τ.
      split; first by eapply release_change. split; first done. intros out after Hafter.
      by apply (run_reduction choose python ptr launch imports fallback K
        _ _ _ _ _ _ _ _ (close_reduction _ (exit_value ptr r) _ _ Hfree)).
  Qed.
End Invocation.
