From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding Named NamedRuns Sequences
  Identity CallbackRefinement CallbackScript.

(* The primitive callee executes in the hook language, which has no
   labels for user callbacks. The caller can choose which callee to
   install without changing the specification of MayRaiseAfter. *)
Inductive completion := DirectReturn | CheckAfter.
Definition callback_calls policy f :=
  match policy with DirectReturn => [f] | CheckAfter => [f; MayFail] end.

Section Implementation.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Local Notation primitive := (sequence_model limit fault).
  Local Notation spec f := (finishing fault (hook_action fault f)).
  Local Notation world := (sequence_state Id).

  Lemma callback_ready policy f x w :
    enabled (hook_action fault f) x w -> script_ready primitive (callback_calls policy f) x w.
  Proof.
    intros Hready. destruct policy.
    - split; [done|by intros].
    - split; first done. intros mid _. split; last by intros.
      exists (Returned tt), mid. split; [by left|done].
  Qed.

  Lemma callback_result policy f x w r after :
    script_result primitive (callback_calls policy f) x w r after <->
      match policy with
      | DirectReturn => hook_action fault f x w r after
      | CheckAfter => spec f x w r after
      end.
  Proof.
    destruct policy; first apply script_one.
    simpl. rewrite script_cons. split.
    - intros [(mid & Hfirst & Hlast)|(e & -> & Herror)].
      + apply script_one in Hlast as [Hout ->]. by exists (Returned tt).
      + exists (Raised e). split; [done|by left].
    - intros [[[]|e] [Hfirst Hout]].
      + left. exists after. split; first done. apply script_one. done.
      + right. exists e. split; last done.
        destruct Hout as [-> | ->]; first done.
        have -> : e = fault.
        { destruct f; simpl in Hfirst; try naive_solver. }
        done.
  Qed.

  Context `{EqDecision Name}.
  Variable arg : Name.
  Local Notation run policy f := (script_action primitive arg (callback_calls policy f)).

  Theorem callback_body_exact policy f x w r after :
    run policy f x w r after <->
      match policy with
      | DirectReturn => hook_action fault f x w r after
      | CheckAfter => spec f x w r after
      end.
  Proof.
    rewrite -(callback_result policy). split.
    - intros Hrun. exact (proj1 (script_action_exact _ _ _ _ _ _ _ (proj1 Hrun)) Hrun).
    - intros Hresult. refine (proj2 (script_action_exact _ _ _ _ _ _ _ _) Hresult).
      apply callback_ready. apply callback_result in Hresult. destruct policy.
      + by exists r, after.
      + destruct Hresult as (prior & Hfirst & _). by exists prior, after.
  Qed.

  Theorem callback_body_safe policy f x w :
    enabled (hook_action fault f) x w ->
    adequate (Λ := named_machine primitive) NotStuck
      (script_start arg (callback_calls policy f) x) (w,None)
      (λ out σ, ∃ r, out = script_exit r ∧ σ.2 = pending_error r ∧ spec f x w r σ.1).
  Proof.
    intros Hready. apply script_adequate; first by apply callback_ready.
    intros r after Hresult. exists r. split; first done. split; first done.
    apply callback_result in Hresult. destruct policy; last done.
    exists r. split; [done|by left].
  Qed.

  Variable receivers : duo Id.
  Local Notation model := (paired_model limit fault receivers).

  Definition dispatch_callbacks policy (f : paired_call) : runtime_action world Id unit :=
    match f with
    | MayRaiseAfter k => run policy k
    | _ => invoke_callback model f
    end.

  Definition installed_model policy := with_callbacks model (dispatch_callbacks policy).

  Theorem dispatch_sound policy : implements_callbacks model (dispatch_callbacks policy).
  Proof.
    intros [f|s|op|f|op]; try apply implements_refl.
    intros x w (r & after & prior & Hfirst & Hout). split.
    - exists prior, after. apply callback_body_exact. destruct policy; first done.
      exists prior. split; [done|by left].
    - intros result final Hrun. apply callback_body_exact in Hrun.
      destruct policy; last done. exists result. split; [done|by left].
  Qed.
End Implementation.
