From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeWrite NativeArguments
  NativeInitialize NativePairWP NativeReturn NativeActivation NativeReply.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage
  DispatchLabels DispatchArguments.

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

  (* The target function is allowed to change the lookup table or
     raise. The direct route passes its actual pointer and indicator
     to the checker, then returns the checked pointer. *)
  Theorem dispatcher_return slot w r σ φ v :
    dispatch_layout d ->
    σ.(st_fntbl) !! check_at c = None ->
    (∀ y, lookup_slot w y ≠ Some (check_at c)) ->
    dispatch_reply c p d slot φ v σ ->
    ∃ τ, proceeds imports w (pending r)
      (plug (ds_resume c d K slot) (of_val (exit_value ptr r))) σ
      (plug K (of_val (exit_value ptr r))) τ ∧
      τ.(st_fntbl) = σ.(st_fntbl) ∧ φ v τ.
  Proof.
    intros Hl Hcheck Hsep Hreturn.
    destruct slot as [a|].
    - destruct Hreturn as [Hpoison Hstore].
      have Hv : has_layout_val (exit_value ptr r) void* by destruct r; apply val_of_loc_n_length.
      destruct (Hstore _ Hv) as (Ha & Hreply & τ & Hfree & Hpost).
      exists τ. split; last exact (conj (proj2 Hfree) Hpost).
      pose (mid := updated (ds_reply d) poison_ptr (exit_value ptr r) σ).
      have Hlayout := Hl. destruct Hlayout as (_ & _ & _ & _ & _ & Hr & _).
      refine (write_in _ _ _ K (dispatch_frame c d) PtrOp (ds_reply d) poison_ptr
        (exit_value ptr r) (ds_check c d) σ _ _ Hr eq_refl Hv Hpoison _).
      refine (load_arguments _ _ _ (ds_return c d K) (check_at c) mid _ _ _ _
        (check_arguments ptr c p d _ r Hl Ha Hreply) _).
      refine (DoImport _ _ _ (ds_return c d K) _ _ mid _ _ _ Hcheck
        (checked_effect ptr c lookup_slot w x r Hsep) _).
      refine (DoStep _ _ _ K _ _ _ _ _ _
        (close_reduction _ (exit_value ptr r) mid τ Hfree) _). apply AtRest.
    - destruct Hreturn as (τ & Hfree & Hpost). exists τ. split; last by split; first apply Hfree.
      refine (DoStep _ _ _ K _ _ _ _ _ _
        (close_reduction _ (exit_value ptr r) σ τ Hfree) _). apply AtRest.
  Qed.
End Return.
