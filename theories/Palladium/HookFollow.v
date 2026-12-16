From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup Text Attributes
  Interop Participants CallExecution.
From SnakeEyes.Palladium Require Import DispatchFollow FollowRelation TailService DescriptorPlan
  GetterHeap HookStackGraph HookStackModel HookStackProgram HookStackLookup HookStackOutcome.

Inductive query_case := TryField | TryMissing | TryReceiver.
Definition query_input c := match c with TryField => 6 | TryMissing => 12 | TryReceiver => 2 end.
Definition query_out c (accept abort : bool) : option nat * api_result nat nat :=
  match c with
  | TryField =>
      if abort then
        if accept then (Some 6,Returned 13) else (None,Raised 7)
      else (Some 14,Raised 31)
  | TryMissing => (Some 12,Raised 15)
  | TryReceiver => (None,Raised 31)
  end.
Definition query_state c (accept abort : bool) : hook_state :=
  match c with
  | TryField => (Replaced, if (abort && accept)%bool then 1 else 0)
  | TryMissing => (Installed abort,2)
  | TryReceiver => (Installed abort,0)
  end.

Section Cases.
  Variable accept : bool.
  Local Notation calls := (hooked_calls accept).
  Definition query_invocation x key := calls 22 [x;key].
  Local Notation query := (use_action query_invocation 2).

  Lemma read_as_key w :
    effect_at (query_invocation 2 6) w (first_reply accept w) (field_after accept w).
  Proof.
    intros r t. rewrite /query_invocation variable_lookup -service_lookup. apply first_read_at.
  Qed.

  (* The getter can return a perfectly live descriptor. Using this
     new identity as a name still fails the runtime string check. *)
  Lemma unrecognized_name n w :
    payload access_strings w.1 n = None ->
    effect_at (query_invocation 2 n) w (Raised 31) w.
  Proof.
    intros Hbad.
    have H : effect_at (calls 26 [2;n]) w (Raised 31) w.
    { intros r t. rewrite plain_lookup. change (generic_get (descriptor_runtime
        hooked_attrs 31 15 calls) 2 n w r t <-> r = Raised 31 ∧ t = w).
      rewrite -descriptor_action /descriptor_plan. cbn [plain_name hooked_attrs].
      by rewrite Hbad. }
    intros r t. rewrite /query_invocation variable_lookup -service_lookup.
    have Hrun := hook_result_at accept _ _ _ _ H r t. by destruct accept.
  Qed.

  Theorem query_exact c abort out t :
    query (query_input c) (Installed abort,0) out t <->
      out = query_out c accept abort ∧ t = query_state c accept abort.
  Proof.
    destruct c.
    - have Hfirst := read_as_key (Installed abort,0).
      have Hsecond := read_as_key (Replaced,1).
      have Hbad := unrecognized_name 14 (Replaced,0) eq_refl.
      destruct abort.
      + destruct accept.
        * exact (two_lookups _ _ _ _ _ _ _ _ Hfirst Hsecond out t).
        * exact (first_aborts _ _ _ _ _ _ Hfirst out t).
      + exact (two_lookups _ _ _ _ _ _ _ _ Hfirst Hbad out t).
    - exact (two_lookups query_invocation _ _ _ 12 (Installed abort,1) (Raised 15)
        (Installed abort,2) (proj1 (cleanup_rebinds accept abort))
        (proj2 (cleanup_rebinds accept abort)) out t).
    - exact (first_aborts query_invocation _ _ _ _ _
        (ill_typed_at accept (Installed abort,0)) out t).
  Qed.

  Corollary query_terminates c abort :
    use_terminates (hooked_stack accept) 22 2 (query_input c)
      (Installed abort,0) (query_out c accept abort) (query_state c accept abort).
  Proof. apply use_exact. by apply query_exact. Qed.
End Cases.
