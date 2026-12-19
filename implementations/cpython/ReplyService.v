From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeSteps NativeStart
  NativeLocals NativeReply NativeFraming NativeReclaim NativeCapacity NativeWordSpace
  NativePaths NativeReadOnly.
From SnakeEyes.CPython Require Import CheckCallFrame VectorServices ReplyLabels ReplySteps
  PendingFields OccurrenceService.

(* Independently choose whether to link the checker or import its
   contract. Its only live dependency for well-formed results is
   the read of the current exception indicator. *)
Definition reply_link c σ :=
  σ.(st_fntbl) !! check_at c = None ∨
  ∃ env, σ.(st_fntbl) !! check_at c = Some (check_body env) ∧
    ck_occurred env = fn_loc (occurred_at c) ∧ occurrence_link c σ.(st_fntbl).

Definition test_bounds {Id} (ptr : pointers Id) c r σ :=
  σ.(st_fntbl) !! check_at c = None ∨
  heap_state_loc_in_bounds (tested_address ptr c r) 0 σ.(st_heap).

Definition test_ready {Id} (ptr : pointers Id) c r σ :=
  test_bounds ptr c r σ ∧ pending_ready ptr c (pending r) σ.(st_fntbl) σ.(st_heap).

Definition checker_space c σ :=
  if σ.(st_fntbl) !! check_at c is Some _ then
    if σ.(st_fntbl) !! occurred_at c is Some _ then 3%nat else 2%nat
  else 0%nat.

Lemma check_layout {Id} (ptr : pointers Id) c p r env :
  Forall2 has_layout_val (check_values c p (exit_value ptr r)) (f_args (check_body env)).*2.
Proof. destruct r; repeat constructor. Qed.

(* Any caller-selected addresses and allocation identifiers are
   permitted. Returning from the checker retires all four arguments
   and does not change the remaining heap bytes. *)
Section Linked.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable c : vector_sites.
  Variable pick : W -> Id -> option addr.
  Variable w : W.
  Local Notation imports := (vector_service ptr c pick).

  Theorem checked_body finite K x r σ :
    reply_link c σ -> (∀ y, pick w y ≠ Some (check_at c)) ->
    heap_state_invariant σ.(st_heap) -> test_ready ptr c r σ ->
    (finite = true -> capacity σ (checker_space c σ)) ->
    follows imports w (pending r) finite
      (read_exit σ (plug K (of_val (exit_value ptr r))))
      (plug K (invoke_c (check_at c) (check_values c (address_of ptr x) (exit_value ptr r)))) σ.
  Proof.
    intros [Hfn|(env & Hfn & Henv & Ho)] Hsep Hvalid Htest Hspace.
    { eapply Advance; first exact (DoImport _ _ _ K _ _ σ _ _ _ Hfn
        (checked_effect ptr c pick w x r Hsep) (AtRest _ _ _ _ _)).
      apply Finish. split; first done. exists σ.(st_heap). split; first by destruct σ.
      by apply read_only_self. }
    destruct Htest as [[H|Hbound] Hview]; first congruence.
    refine (read_arguments imports w (pending r) finite K _ (check_body env)
      (check_values c (address_of ptr x) (exit_value ptr r)) σ
      (occurrence_slots c σ.(st_fntbl)) _ Hfn eq_refl ltac:(repeat constructor)
      (check_layout ptr c _ r env) Hvalid _ _).
    { intros H. apply (capacity_words σ (checker_space c σ)); last by apply Hspace.
      unfold checker_space, occurrence_slots. rewrite Hfn.
      destruct (σ.(st_fntbl) !! occurred_at c); done. }
    intros args hs Hargs Hread Hgrow Hroom Hclose.
    have Hb := growing_bounds _ _ _ _ Hgrow Hbound.
    change (Forall2 has_layout_loc args [void*;void*;void*;void*]) in Hargs.
    inversion Hargs as [|a ? t ? H1 Ht]; subst.
    inversion Ht as [|b ? u ? _ Hu]; subst.
    inversion Hu as [|l ? v ? H3 Hv]; subst.
    inversion Hv as [|d ? ? ? _ Hd]; subst. inversion Hd; subst.
    unfold readable, check_values in Hread.
    inversion Hread as [|? ? ? ? Hthread Htail]; subst.
    inversion Htail as [|? ? ? ? _ Htail']; subst.
    inversion Htail' as [|? ? ? ? Hresult _]; subst.
    pose (mid := entry_state σ hs).
    pose (ctx := indicator_context env a b l d K r).
    eapply Advance.
    { refine (reply_decide ptr c pick w env a b l d K mid r _ _ _ H3 Hresult _).
      - destruct r; [by apply heap_loc_eq_alloc_NULL|apply heap_loc_eq_NULL_NULL].
      - refine (reply_ask ptr c pick w env a b l d K mid r _ _ Henv H1 Hthread _).
        apply AtRest. }
    eapply follows_bind; first exact (read_occurrence ptr c pick w finite ctx (pending r) mid
      Ho (proj2 (proj2 Hgrow)) (pending_grows _ _ _ _ _ _ Hgrow Hview) Hroom).
    intros q τ (-> & t & -> & Hsame).
    destruct (Hclose t Hsame) as (out & Hfree & Hout).
    eapply Advance; last exact (read_finish _ _ _ _ σ _ out Hout).
    refine (reply_checked ptr c pick w env a b l d K (entry_state σ t) r _ _
      (growing_bounds _ _ _ _ (proj1 Hsame) Hb) _).
    refine (reply_return ptr c pick w env a b l d K (entry_state σ t) r _ H3 _ Hfree).
    cbn [st_heap entry_state]. by rewrite (proj2 Hsame).
  Qed.
End Linked.
