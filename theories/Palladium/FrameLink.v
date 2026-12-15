From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language ReturnObject.

(* One object-valued frame followed by a fresh scalar frame. The
   caller starts with one local, the returned object, and no registers.
   A propagated error bypasses the caller entirely. *)
Inductive linked_process (Id F : Type) :=
  | Callee (p : process Id (result_call F)) (next : code F)
  | Caller (p : process Id F).
Arguments Callee {Id F} _ _.
Arguments Caller {Id F} _.

Definition linked_state W Id :=
  (machine_state (result_world W Id) Id + machine_state W Id)%type.
Definition linked_value {Id F} (out : outcome Id) : linked_process Id F := Caller (Finished out).
Definition linked_finished {Id F} (p : linked_process Id F) :=
  match p with Callee _ _ => None | Caller q => finished q end.
Definition start_caller {Id F} (r : api_result Id Id) (next : code F) : process Id F :=
  match r with Returned y => Running [y] next | Raised e => Finished (Raised e) end.

Section Link.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation command := (linked_process Id F).
  Local Notation world := (linked_state W Id).

  (* A malformed combination of status, channel and pending exception
     has no transfer step. It is ruled out by object_typed. *)
  Inductive linked_step : command -> world -> command -> world -> Prop :=
    | RunCallee p σ q τ next :
        transition (return_model m) p σ q τ ->
        linked_step (Callee p next) (inl σ) (Callee q next) (inl τ)
    | Deliver w r next :
        linked_step (Callee (Finished (result_status r)) next)
          (inl ((w,result_channel r),pending_error r))
          (Caller (start_caller r next)) (inr (w,pending_error r))
    | RunCaller p σ q τ :
        transition m p σ q τ ->
        linked_step (Caller p) (inr σ) (Caller q) (inr τ).

  Definition linked_primitive p σ (obs : list unit) q τ forks :=
    obs = [] ∧ forks = ([] : list command) ∧ linked_step p σ q τ.

  Lemma linked_language_laws : LanguageMixin linked_value linked_finished linked_primitive.
  Proof.
    constructor.
    - done.
    - intros [p k|[xs zs c|out|xs zs e k]] v; by simpl; intros [= <-].
    - intros p σ obs q τ forks (_ & _ & H). destruct H; try done.
      simpl. by destruct H.
  Qed.

  Definition linked_machine : language := Language linked_language_laws.

  Lemma deliver_unique w r next q τ :
    linked_step (Callee (Finished (result_status r)) next)
      (inl ((w,result_channel r),pending_error r)) q τ ->
    q = Caller (start_caller r next) ∧ τ = inr (w,pending_error r).
  Proof.
    intros H. inversion H as [p σ q' τ' next' Hstep|w' r' next' Hs Hstate|]; subst.
    - inversion Hstep.
    - destruct r, r'; simpl in *; split; congruence.
  Qed.

  (* Each side embeds the existing language until its own exit. *)
  Record frame_embedding {V B : Type} (source : runtime_model V Id Slot B)
      (wrap : process Id B -> command) (inject : machine_state V Id -> world) : Prop := {
    wrap_nonvalue p : finished p = None -> linked_finished (wrap p) = None;
    wrap_forward p σ q τ :
      transition source p σ q τ -> linked_step (wrap p) (inject σ) (wrap q) (inject τ);
    wrap_backward p σ q τ :
      finished p = None -> linked_step (wrap p) (inject σ) q τ ->
      ∃ p' σ', q = wrap p' ∧ τ = inject σ' ∧ transition source p σ p' σ'
  }.

  Lemma callee_embedding next :
    frame_embedding (return_model m) (λ p, Callee p next) inl.
  Proof.
    constructor; [done|by intros; constructor|].
    intros p σ q τ Hval Hstep. inversion Hstep; subst; [by do 2 eexists|done].
  Qed.

  Lemma caller_embedding : frame_embedding m Caller inr.
  Proof.
    constructor; [done|by intros; constructor|].
    intros p σ q τ Hval Hstep. inversion Hstep; subst. by do 2 eexists.
  Qed.
End Link.
