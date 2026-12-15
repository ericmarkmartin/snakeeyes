From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language ReturnObject FrameLink FrameBounds
  Lockstep Named Lowering Simulation Correspondence.

(* The caller introduces its own argument name. The callee's
   locals and registers do not enter that scope. *)
Inductive named_link (Name Id F : Type) :=
  | NamedCallee (p : named_process Name Id (result_call F)) (argument : Name) (next : named Name F)
  | NamedCaller (p : named_process Name Id F).
Arguments NamedCallee {Name Id F} _ _ _.
Arguments NamedCaller {Name Id F} _.

Definition named_value {Name Id F} (v : outcome Id) : named_link Name Id F :=
  NamedCaller (NamedFinished v).
Definition named_result {Name Id F} (p : named_link Name Id F) :=
  match p with NamedCallee _ _ _ => None | NamedCaller q => named_finished q end.
Definition enter_named {Name Id F} (r : api_result Id Id) arg (next : named Name F) :=
  match r with
  | Returned y => NamedFrame [(arg,y)] [] next
  | Raised e => NamedFinished (Raised e)
  end.
Definition apply_named {Name Id F} (xs : list (Name * Id)) body arg (next : named Name F) :=
  NamedCallee (NamedFrame xs [] body) arg next.

Section Link.
  Context `{EqDecision Name} {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation term := (named_link Name Id F).
  Local Notation world := (linked_state W Id).

  Inductive named_link_step : term -> world -> term -> world -> Prop :=
    | NamedRunCallee p σ q τ arg next :
        named_step (return_model m) p σ q τ ->
        named_link_step (NamedCallee p arg next) (inl σ) (NamedCallee q arg next) (inl τ)
    | NamedDeliver w r arg next :
        named_link_step (NamedCallee (NamedFinished (result_status r)) arg next)
          (inl ((w,result_channel r),pending_error r))
          (NamedCaller (enter_named r arg next)) (inr (w,pending_error r))
    | NamedRunCaller p σ q τ :
        named_step m p σ q τ ->
        named_link_step (NamedCaller p) (inr σ) (NamedCaller q) (inr τ).

  Lemma named_link_laws : LanguageMixin named_value named_result (quiet named_link_step).
  Proof.
    constructor.
    - done.
    - intros [p a k|[xs zs c|out|xs zs e a k]] v; by simpl; intros [= <-].
    - intros p σ obs q τ forks (_ & _ & Hstep). destruct Hstep; try done.
      simpl. by destruct H.
  Qed.

  Definition named_linked_machine := Language named_link_laws.

  Definition lower_link (p : term) : option (linked_process Id F) :=
    match p with
    | NamedCallee q arg next =>
        match lower_process q, lower [arg] [] next with
        | Some c, Some k => Some (Callee c k)
        | _, _ => None
        end
    | NamedCaller q => Caller <$> lower_process q
    end.

  Lemma lower_delivery r arg next k :
    lower [arg] [] next = Some k ->
    lower_link (NamedCaller (enter_named r arg next)) = Some (Caller (start_caller r k)).
  Proof. intros H. destruct r; last done. simpl. by rewrite H. Qed.

  Lemma lower_link_forward p σ q τ c :
    lower_link p = Some c -> named_link_step p σ q τ ->
    ∃ d, linked_step m c σ d τ ∧ lower_link q = Some d.
  Proof.
    intros Hcode Hstep. destruct Hstep as
      [p σ q τ arg next Hstep|w r arg next|p σ q τ Hstep]; simpl in Hcode.
    - destruct (lower_process p) as [b|] eqn:Hp; last discriminate.
      destruct (lower [arg] [] next) as [k|] eqn:Hk; last discriminate.
      injection Hcode as <-.
      destruct (lower_forward _ _ _ _ _ _ Hp Hstep) as (d & Hs & Hd).
      exists (Callee d k). split; first by constructor. simpl. by rewrite Hk Hd.
    - destruct (lower [arg] [] next) as [k|] eqn:Hk; last discriminate.
      injection Hcode as <-. eexists. split; first apply Deliver. by apply lower_delivery.
    - apply fmap_Some in Hcode as (b & Hp & ->).
      destruct (lower_forward _ _ _ _ _ _ Hp Hstep) as (d & Hs & Hd).
      exists (Caller d). split; first by constructor. simpl. by rewrite Hd.
  Qed.

  Lemma lower_link_backward p σ c d τ :
    lower_link p = Some c -> linked_step m c σ d τ ->
    ∃ q, named_link_step p σ q τ ∧ lower_link q = Some d.
  Proof.
    destruct p as [p arg next|p]; simpl; intros Hcode Hstep.
    - destruct (lower_process p) as [b|] eqn:Hp; last discriminate.
      destruct (lower [arg] [] next) as [k|] eqn:Hk; last discriminate.
      injection Hcode as <-. inversion Hstep as [p' σ' q τ' next' Hs|w r next'|]; subst.
      + destruct (lower_backward _ _ _ _ _ _ Hp Hs) as (u & Hsource & Hu).
        exists (NamedCallee u arg next). split; first by constructor. simpl. by rewrite Hu Hk.
      + have Hv := same_result _ _ Hp. destruct p; try discriminate. injection Hv as ->.
        exists (NamedCaller (enter_named r arg next)). split; first apply NamedDeliver.
        by apply lower_delivery.
    - apply fmap_Some in Hcode as (b & Hp & ->).
      inversion Hstep as [| |p' σ' q τ' Hs]; subst.
      destruct (lower_backward _ _ _ _ _ _ Hp Hs) as (u & Hsource & Hu).
      exists (NamedCaller u). split; first by constructor. simpl. by rewrite Hu.
  Qed.

  Local Definition source := Sequential named_value named_result named_link_step named_link_laws.
  Local Definition target := Sequential linked_value linked_finished
    (linked_step m) (linked_language_laws m).
  Local Definition compiled p c := lower_link p = Some c.
  Local Definition reverse c p := compiled p c.

  Local Lemma forward : simulates source target compiled.
  Proof. intros p σ q τ c. exact (lower_link_forward p σ q τ c). Qed.

  Local Lemma backward : simulates target source reverse.
  Proof. intros c σ d τ p. exact (lower_link_backward p σ c d τ). Qed.

  Lemma linked_results p c :
    lower_link p = Some c -> named_result p = linked_finished c.
  Proof.
    destruct p as [p arg next|p]; simpl; intros Hcode.
    - destruct (lower_process p); last discriminate.
      destruct (lower [arg] [] next); last discriminate. by injection Hcode as <-.
    - apply fmap_Some in Hcode as (b & Hp & ->). by apply same_result.
  Qed.

  Local Notation before := (nsteps (Λ := named_linked_machine)).
  Local Notation after := (nsteps (Λ := linked_machine m)).

  Theorem compile_steps p c σ n κ ρ :
    lower_link p = Some c -> before n ([p],σ) κ ρ ->
    ∃ q d τ, ρ = ([q],τ) ∧ lower_link q = Some d ∧ after n ([c],σ) κ ([d],τ).
  Proof. apply (simulate_steps source target compiled); exact forward. Qed.

  Theorem reflect_steps p c σ n κ ρ :
    lower_link p = Some c -> after n ([c],σ) κ ρ ->
    ∃ d q τ, ρ = ([d],τ) ∧ lower_link q = Some d ∧ before n ([p],σ) κ ([q],τ).
  Proof. apply (simulate_steps target source reverse); exact backward. Qed.

  Theorem compile_link_adequacy p c σ (φ : outcome Id -> world -> Prop) :
    lower_link p = Some c ->
    (adequate (Λ := named_linked_machine) NotStuck p σ φ <->
      adequate (Λ := linked_machine m) NotStuck c σ φ).
  Proof.
    apply (lockstep_adequacy source target compiled linked_results forward backward).
  Qed.

  Corollary lift_frames (xs : list (Name * Id)) body arg next c k σ φ :
    lower xs.*1 [] body = Some c -> lower [arg] [] next = Some k ->
    adequate (Λ := linked_machine m) NotStuck (Callee (Running xs.*2 c) k) σ φ ->
    adequate (Λ := named_linked_machine) NotStuck (apply_named xs body arg next) σ φ.
  Proof.
    intros Hbody Hnext. have Hlower : lower_link (apply_named xs body arg next) =
      Some (Callee (Running xs.*2 c) k).
    { by rewrite /apply_named /lower_link /lower_process Hbody Hnext. }
    apply (proj2 (compile_link_adequacy _ _ σ φ Hlower)).
  Qed.

  Corollary named_link_completion p c σ φ n κ ρ :
    lower_link p = Some c ->
    adequate (Λ := named_linked_machine) NotStuck p σ φ ->
    before n ([p],σ) κ ρ ->
    ∃ k v υ, n + k <= linked_remaining c ∧ before k ρ [] ([named_value v],υ) ∧ φ v υ.
  Proof.
    intros Hlower Hsafe Hprefix.
    apply (proj1 (compile_link_adequacy p c σ φ Hlower)) in Hsafe.
    destruct (compile_steps p c σ n κ ρ Hlower Hprefix)
      as (q & d & τ & -> & Hq & Hsteps).
    destruct (linked_complete_prefix m _ _ _ _ _ _ Hsafe Hsteps)
      as (k & v & υ & Hbound & Hsuffix & Hφ).
    destruct (reflect_steps _ _ _ _ _ _ Hq Hsuffix)
      as (e & r & ω & [= <- <-] & Hr & Hrun).
    have Hv := linked_results _ _ Hr.
    destruct r as [a name next|[xs zs b|out|xs zs err name no]]; try discriminate.
    injection Hv as ->. by exists k, v, υ.
  Qed.
End Link.
