From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Lockstep ReturnObject FrameExecution.

(* Single-threaded, exact-cost rules for object-returning frames.
   A local lookup is a premise. Even the captured error occupies a
   real stack slot during the subsequent instructions. *)
Section Rules.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation active := (return_model m).
  Local Notation transition_of := (transition active).
  Local Definition side :=
    Sequential Finished finished transition_of (language_laws active).
  Local Notation term := (process Id (result_call F)).
  Local Notation state := (machine_state (result_world W Id) Id).
  Implicit Types (p : term) (σ τ : state) (r : api_result Id Id).

  Definition object_steps p w old k r after :=
    frame_steps active p ((w,None),old) k (Finished (result_status r))
      ((after,result_channel r),pending_error r).

  Local Lemma more p σ k v τ :
    finished p = None ->
    frame_steps active p σ k (Finished v) τ <->
    ∃ count q υ, k = S count ∧ transition_of p σ q υ ∧
      frame_steps active q υ count (Finished v) τ.
  Proof.
    intros Hp. destruct k as [|k].
    - split; first by inversion 1; subst. by intros (? & ? & ? & Hbad & _).
    - rewrite /frame_steps (sequential_more side).
      split; [intros (q & υ & Hstep & Hnext); by exists k, q, υ|
        intros (count & q & υ & [= <-] & Hstep & Hnext); by exists q, υ].
  Qed.

  Lemma stopped_error e w k r after :
    object_steps (Finished (Raised e)) w (Some e) k r after <->
    k = 0 ∧ r = Raised e ∧ after = w.
  Proof.
    split; last by intros (-> & -> & ->); constructor.
    intros (-> & He & Hs)%finished_frame. destruct r; simpl in *; by simplify_eq.
  Qed.

  Lemma capture_steps xs e failure w k r after :
    object_steps (Catching xs [] e failure) w (Some e) k r after <->
    ∃ count, k = S count ∧ object_steps (Running (e::xs) failure) w None count r after.
  Proof.
    rewrite /object_steps more; last done. split.
    - intros (count & q & υ & -> & Hstep & Hnext). inversion Hstep; subst. by exists count.
    - intros (count & -> & Hnext). do 3 eexists. split; first done.
      split; [by constructor|exact Hnext].
  Qed.

  Lemma publish_steps xs j y w k r after :
    xs !! j = Some y ->
    object_steps (Running xs (ReturnObject j)) w None k r after <->
    k = 2 ∧ r = Returned y ∧ after = w.
  Proof.
    intros Hj. split; last by intros (-> & -> & ->); apply return_object_steps.
    rewrite /object_steps more; last done. intros (count & q & υ & -> & Hstep & Hnext).
    inversion Hstep; subst.
    lazymatch goal with
    | Hget : xs !! j = Some ?z, Hact : invoke_callback _ _ ?z _ _ _ |- _ =>
        rewrite Hj in Hget; injection Hget as <-; destruct Hact as (_ & -> & ->)
    end.
    apply more in Hnext as (steps & t & τ & -> & Hreturn & Hnext); last done.
    inversion Hreturn; subst. apply finished_frame in Hnext as (-> & He & Hs).
    destruct r; simpl in *; by simplify_eq.
  Qed.

  Lemma read_steps xs j x n next w k r after :
    xs !! j = Some x ->
    object_steps (Running xs (BindItem j n next)) w None k r after <->
    ∃ count value mid, k = S count ∧ read_payload m n x w value mid ∧
      object_steps (bind_object xs [] next value) mid (pending value) count r after.
  Proof.
    intros Hj. rewrite /object_steps more; last done. split.
    - intros (count & q & υ & -> & Hstep & Hnext). inversion Hstep; subst.
      lazymatch goal with
      | Hget : xs !! j = Some ?z, Hact : read_payload _ _ ?z _ ?v ?s |- _ =>
          rewrite Hj in Hget; injection Hget as <-; destruct s as [mid channel];
          destruct Hact as (_ & Hread & Hch); simpl in Hch; subst channel;
          by exists count, v, mid
      end.
    - intros (count & value & mid & -> & Hread & Hnext).
      exists count, (bind_object xs [] next value), ((mid,None),pending value).
      split; first done. split; last done. eapply BindItemStep; first done.
      by split; [done|split; [exact Hread|]].
  Qed.

  Definition guarded_call f j (next : code (result_call F)) failure :=
    match failure with
    | None => Call (Invoke f) j next
    | Some handler => TryCall (Invoke f) j next handler
    end.

  Definition resume_call (xs : list Id) (next : code (result_call F)) failure answer :=
    match failure with
    | None => resume xs [] next answer
    | Some handler => try_resume xs [] next handler answer
    end.

  Lemma invoke_steps xs j x f next failure w k r after :
    xs !! j = Some x ->
    object_steps (Running xs (guarded_call f j next failure)) w None k r after <->
    ∃ count value mid, k = S count ∧ invoke_callback m f x w value mid ∧
      object_steps (resume_call xs next failure value) mid (pending value) count r after.
  Proof.
    intros Hj. rewrite /object_steps more; last done. split.
    - intros (count & q & υ & -> & Hstep & Hnext).
      destruct failure; inversion Hstep; subst;
        lazymatch goal with
        | Hget : xs !! j = Some ?z, Hact : invoke_callback _ _ ?z _ ?v ?s |- _ =>
            rewrite Hj in Hget; injection Hget as <-; destruct s as [mid channel];
            destruct Hact as (_ & Hcall & Hch); simpl in Hch; subst channel;
            by exists count, v, mid
        end.
    - intros (count & value & mid & -> & Hcall & Hnext).
      exists count, (resume_call xs next failure value), ((mid,None),pending value).
      split; first done. split; last done. destruct failure.
      + eapply TryCallStep; first done. by split; [done|split; [exact Hcall|]].
      + eapply CallStep; first done. by split; [done|split; [exact Hcall|]].
  Qed.
End Rules.
