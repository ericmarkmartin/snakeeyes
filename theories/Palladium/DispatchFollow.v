From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Loan Interop.
From SnakeEyes.Palladium Require Import Language Binding Lockstep StackWP StackRuns
  SequentialWP SequentialRuns SequentialFollow FollowBinding RetryBinding RetryDispatch
  RetryStackRuns DescriptorContract UseResult.

(* Reuse a successful result as the next key. An exception exits
   immediately with its own pending indicator. There is no cleanup
   step or hidden reinitialization. *)
Definition use_next {Id E C K} f x (out : api_result Id E) :
    option Id * api_result Id E + control Id E C K :=
  match out with
  | Returned y => inr (Dispatching f [x;y] [])
  | Raised e => inl (None,Raised e)
  end.
Definition combine_keys {Id E} (first second : api_result Id E) :=
  (match first with Returned y => Some y | Raised _ => None end, second).

Definition use_action {W X A E} (op : X -> A -> effect W A E)
    x key w (out : option A * api_result A E) u :=
  match out with
  | (None,Raised e) => op x key w (Raised e) u
  | (None,Returned _) => False
  | (Some y,r) => ∃ mid, op x key w (Returned y) mid ∧ op x y mid r u
  end.

Section Machine.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Variable f x : Id.
  Local Notation inner := (stack_sequence p).
  Local Notation call_at k := (Dispatching f [x;k] []).
  Local Notation invoke := (λ obj key, call (stack_semantics p) f [obj;key]).
  Definition use_stack := follow_sequence inner inner (use_next f x) combine_keys.
  Definition use_start k := use_first inner inner (use_next f x) combine_keys (call_at k).
  Definition use_terminates key w out u :=
    ∃ n, completes_in use_stack n (use_start key) (w,None) out (u,pending out.2).

  Lemma complete_call key n w r u err :
    completes_in inner n (call_at key) (w,None) r (u,err) ->
    err = pending r ∧ invoke x key w r u.
  Proof.
    intros Hrun. have H := stack_attempt_indicator p f [x;key] n w r u err Hrun.
    split; first done. subst err. apply call_termination. by exists n.
  Qed.

  Theorem use_exact key w out u :
    use_terminates key w out u <-> use_action invoke x key w out u.
  Proof.
    split.
    - intros [n Hrun]. apply follow_cost in Hrun as
        ([y|e] & [v err] & k & l & _ & Hfirst & Hnext).
      + destruct Hnext as (r & Hsecond & <-).
        destruct (complete_call _ _ _ _ _ _ Hfirst) as [-> Hcall].
        exists v. split; first done. by apply call_termination; exists l.
      + destruct Hnext as [_ [<- [= -> ->]]]. by eapply complete_call.
    - destruct out as [[y|] r].
      + intros (v & [k Hfirst]%call_termination & [l Hsecond]%call_termination).
        exists (k + l). apply follow_cost. exists (Returned y),(v,None),k,l.
        split; first done. split; first done. by exists r.
      + destruct r as [z|e]; first done. intros [n Hfirst]%call_termination. exists n. apply follow_cost.
        exists (Raised e),(u,Some e),n,0. split; first by rewrite Nat.add_0_r.
        split; first done. by split.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable δ : gname.
  Definition complete_dispatch := sequential_entry inner δ dispatch_start.

  (* [stack_call] is open to arbitrary caller stacks. Close an entry
     with the empty stack before running the composed client. *)
  Theorem dispatch_closed (m : call_semantics W Id E Frame Native) runtime hold :
    call_spec m (physical δ runtime) hold (stack_call p δ) -∗
    call_spec m (physical δ runtime) hold complete_dispatch.
  Proof.
    iIntros "#H". iPoseProof (dispatch_loan p m δ runtime hold with "H") as "#Hloan".
    iIntros "!>" (g xs w) "Hg Hxs Hw".
    iPoseProof ("Hloan" $! (g,xs) w with "[Hg Hxs] Hw") as "Hrun"; first by iFrame.
    iApply (run_wand with "Hrun"). iIntros (out) "Hr".
    iDestruct "Hr" as (v Hstep) "(([Hg Hxs] & Hr) & Hv)".
    iExists v. by iFrame.
  Qed.

  Lemma wp_use_result k Φ :
    run (use_result (registered_pair f complete_dispatch)) (x,k) Φ -∗
    sequential_wp use_stack δ (use_start k) Φ.
  Proof.
    iIntros "H".
    iApply (wp_follow inner inner (use_next f x) combine_keys δ (call_at k) Φ).
    iApply (sequential_wand inner δ (call_at k) with "H"). by iIntros ([y|e]) "H".
  Qed.
End Machine.
