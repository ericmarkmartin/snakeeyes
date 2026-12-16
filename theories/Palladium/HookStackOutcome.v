From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct PrivateExample
  TailService FallbackControl FallbackExact GetterHeap GetterModel GetterProgram GetterPath
  GetterOutcome HookStackGraph HookStackModel HookStackProgram HookStackPath HookStackLookup.

(* A saved function is chosen in [w]. The fallback itself executes
   after any mutation by the primary and by exception cleanup. *)
Definition backup_reply w n : api_result nat nat :=
  if Nat.eqb (saved_hook w) 27 then Returned n else Raised 15.
Definition matched_hook accept (reply : api_result nat nat) :=
  match reply with Returned _ => false | Raised e => catches_hook accept e end.
Definition routed_reply accept w n reply :=
  if matched_hook accept reply then backup_reply w n else reply.
Definition routed_after accept reply mid :=
  if matched_hook accept reply then after_hook_clear mid else mid.

Section Outcome.
  Variable accept : bool.
  Local Notation calls := (hooked_calls accept).
  Local Notation matches := (catches_hook accept).
  Local Notation host := (hooked_host accept).
  Local Notation direct := (plain_through hooked_api via_descriptor via_hooks matches
    clear_hook hook_dispatch hooked_native).
  Local Notation hooked := (hooks_through hooked_api via_descriptor via_hooks matches
    clear_hook hook_dispatch hooked_native).

  Lemma hook_echo d w : effect_at (calls 8 [d]) w (Returned d) w.
  Proof.
    intros r t. have H : hook_dispatch 8 [d] w = NativeEntry Echo by done.
    rewrite /hooked_calls (call_selected (hooked_semantics accept) _ _ _ _ H). apply native_echo_run.
  Qed.

  Lemma hook_target_at w :
    effect_at (resolve_global hooked_api 12) w (access_answer 8 w.1) (after_hook_getter w).
  Proof. destruct w as [v count]. apply extend_effect_at, access_target_at. Qed.

  Lemma hook_getter_at d x c w :
    effect_at (calls 4 [d;x;c]) w (access_answer d w.1) (after_hook_getter w).
  Proof.
    intros r t. eapply iff_trans; first exact (getter_through hook_dispatch hooked_api host
      (read_frame_slot accept) hooked_native d x c w _ _ eq_refl (hook_target_at w) r t).
    destruct w as [[[|]|] k]; [done|apply hook_echo|apply hook_echo].
  Qed.

  Lemma plain_field_at w :
    effect_at (calls 26 [2;6]) w (read_outcome false w.1) (after_hook_getter w).
  Proof.
    intros r t. eapply iff_trans; first exact (direct 26 [2;6] w eq_refl r t). rewrite hooked_read.
    destruct w as [[[|]|] k]; [apply hook_getter_at|apply hook_getter_at|done].
  Qed.

  Lemma plain_missing_at w : effect_at (calls 26 [2;12]) w (Raised 15) w.
  Proof. intros r t. eapply iff_trans; first exact (direct 26 [2;12] w eq_refl r t).
    by rewrite (proj1 (hooked_error w)). Qed.
  Lemma plain_type_at w : effect_at (calls 26 [2;2]) w (Raised 31) w.
  Proof. intros r t. eapply iff_trans; first exact (direct 26 [2;2] w eq_refl r t).
    by rewrite (proj2 (hooked_error w)). Qed.

  Lemma saved_call_at w n u :
    effect_at (calls (saved_hook w) [2;n]) u (backup_reply w n) u.
  Proof.
    have Hold : effect_at (calls 27 [2;n]) u (Returned n) u.
    { intros r t. eapply iff_trans; first exact (original_hook hooked_api via_descriptor via_hooks
        matches clear_hook hook_dispatch hooked_native 2 n u eq_refl r t).
      apply hook_echo. }
    have Hnew : effect_at (calls 29 [2;n]) u (Raised 15) u.
    { intros r t. eapply iff_trans; first exact (replacement_hook hooked_api via_descriptor via_hooks
        matches clear_hook hook_dispatch hooked_native 2 n u eq_refl r t).
      apply plain_missing_at. }
    destruct w as [[b|] [|k]]; [exact Hold|exact Hnew|exact Hnew|exact Hnew].
  Qed.

  Lemma hook_result_at w n reply mid :
    effect_at (calls 26 [2;n]) w reply mid ->
    effect_at (calls 3 [2;n]) w (routed_reply accept w n reply) (routed_after accept reply mid).
  Proof.
    intros H r t. eapply iff_trans; first exact (hooked 3 [2;n] w eq_refl r t).
    eapply iff_trans; first exact (backup_at _ matches clear_hook calls _ _ _ _ _ (hook_targets n w) reply mid H r t).
    unfold finish_pair, routed_reply, routed_after. destruct reply as [y|e]; first done.
    cbn [retry_target matched_hook]. destruct (catches_hook accept e); last done.
    split.
    - intros (u & Hu & Hrun). unfold clear_hook in Hu. subst u. by apply saved_call_at.
    - intros Hout. exists (after_hook_clear mid). split; first done. by apply saved_call_at.
  Qed.
End Outcome.

Definition first_reply accept w := routed_reply accept w 6 (read_outcome false w.1).
Definition field_after accept w :=
  routed_after accept (read_outcome false w.1) (after_hook_getter w).
Definition field_reply accept (again : bool) w :=
  match first_reply accept w with
  | Returned y => Returned (if again then 13 else y)
  | Raised e => Raised e
  end.

Section Clients.
  Variable accept : bool.
  Local Notation calls := (hooked_calls accept).
  Local Notation host := (hooked_host accept).
  Local Notation field := (calls 3 [2;6]).

  Lemma first_read_at w : effect_at field w (first_reply accept w) (field_after accept w).
  Proof. by apply hook_result_at, plain_field_at. Qed.

  Lemma read_after_at w :
    effect_at field (field_after accept w) (Returned 13) (field_after accept w).
  Proof.
    unfold field_after, routed_after.
    destruct (matched_hook accept (read_outcome false w.1)); apply first_read_at.
  Qed.

  Theorem reader_result_at again w :
    effect_at (calls (reader again) [2]) w (field_reply accept again w) (field_after accept w).
  Proof.
    intros r t. have H := first_read_at w. unfold field_reply. destruct again.
    - eapply iff_trans; first exact (repeated_through hook_dispatch hooked_api host
        (read_frame_slot accept) hooked_native 2 w eq_refl r t).
      destruct (first_reply accept w) as [y|e].
      + eapply iff_trans; first exact (chain_at _ (λ _, field) _ _ _ H r t).
        apply read_after_at.
      + exact (chain_error_at _ (λ _, field) _ _ _ H r t).
    - eapply iff_trans; first exact (read_through hook_dispatch hooked_api host
        (read_frame_slot accept) hooked_native 2 w eq_refl r t).
      destruct (first_reply accept w); apply H.
  Qed.

  Lemma missing_at w :
    effect_at (calls 22 [2;12]) w (backup_reply w 12) (after_hook_clear w).
  Proof.
    intros r t. rewrite variable_lookup -service_lookup.
    exact (hook_result_at accept _ _ _ _ (plain_missing_at accept w) r t).
  Qed.

  (* Alias receiver and name. Type failure cannot run cleanup. *)
  Lemma ill_typed_at w : effect_at (calls 22 [2;2]) w (Raised 31) w.
  Proof.
    intros r t. rewrite variable_lookup -service_lookup.
    have H := hook_result_at accept _ _ _ _ (plain_type_at accept w) r t.
    by destruct accept.
  Qed.

  (* No mutation by the primary is needed here. The clear itself
     changes the next method selection. The replacement raises a
     matching exception but its exception is never cleared again. *)
  Example cleanup_rebinds b :
    effect_at (calls 22 [2;12]) (Installed b,0) (Returned 12) (Installed b,1) ∧
    effect_at (calls 22 [2;12]) (Installed b,1) (Raised 15) (Installed b,2).
  Proof. split; apply missing_at. Qed.
End Clients.

Example getter_rebinds :
  effect_at (hooked_calls true 10 [2]) (Installed true,0) (Returned 6) (Replaced,1) ∧
  effect_at (hooked_calls true 24 [2]) (Installed true,0) (Returned 13) (Replaced,1) ∧
  effect_at (hooked_calls false 24 [2]) (Installed true,0) (Raised 7) (Replaced,0).
Proof.
  split; first exact (reader_result_at true false (Installed true,0)).
  split; [exact (reader_result_at true true (Installed true,0))|
    exact (reader_result_at false true (Installed true,0))].
Qed.
