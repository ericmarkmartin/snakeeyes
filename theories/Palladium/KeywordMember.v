From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text VectorArguments Evaluation Interop
  CallStack Participants CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import ParticipantSum MemberRuns ParameterPlan ParameterCall
  ParameterReport KeywordPack KeywordExpression KeywordDynamic KeywordNative Expression.

Definition deferred_defaults {W Id} (_ : list Id) (_ : option Id) (w u : W) := u = w.
Definition unsupported_keyword {W Id} (err : Id) : effect W Id Id :=
  λ w r u, r = Raised err ∧ u = w.

Section Member.
  Context {W Id : Type}.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Variable err : Id.
  Local Notation native := (keyword_participant tm signature err).
  Local Notation request := (keyword_request tm signature).

  Lemma local_forward_keywords calls w r out after :
    local_run native calls (ForwardKeywords r) (w,pending r) out after <->
      out = r ∧ after = w.
  Proof.
    split; last by intros [-> ->]; constructor; constructor.
    inversion 1 as [c s v u Hstep|c s q u e v t Hstep Hmore|
      c s f xs k u b mid v t Hstep Hcall Hrest]; subst; inversion Hstep; subst; done.
  Qed.

  Lemma local_keywords calls w tag raw out after :
    local_run native calls (PrepareKeywords tag raw) (w,None) out after <->
    match request w tag raw with
    | Some (f,xs) => calls f xs w out after
    | None => out = Raised err ∧ after = w
    end.
  Proof.
    split.
    - inversion 1 as [c s r t Hstep|c s q t e r u Hstep Hmore|
        c s f xs k t v mid r u Hstep Hcall Hrest]; subst;
        inversion Hstep; subst; unfold keyword_command in *;
        destruct (request _ _ _) as [[g ys]|] eqn:Hreq; try discriminate;
        simplify_eq; try done.
      apply local_forward_keywords in Hrest as [-> ->]. done.
    - destruct (request _ _ _) as [[f xs]|] eqn:Hreq.
      + intros Hcall. eapply LocalRequest with (k:=tt); [|exact Hcall|by apply local_forward_keywords].
        have Hcmd : keyword_command tm signature err w tag raw = Request f xs tt.
        { by rewrite /keyword_command Hreq. }
        rewrite -Hcmd. constructor.
      + intros [-> ->]. constructor.
        have Hcmd : keyword_command tm signature err w tag raw = Respond (Raised err).
        { by rewrite /keyword_command Hreq. }
        rewrite -Hcmd. constructor.
  Qed.

  Context {Frame Native C K : Type}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable member : participant_embedding native (program_part p).
  Local Notation m := (stack_semantics p).

  Lemma member_keywords tag f raw w out after :
    enter m (member_label member tag) f raw w out after <->
    match request w tag raw with
    | Some (g,xs) => call m g xs w out after
    | None => out = Raised err ∧ after = w
    end.
  Proof. rewrite (executed_member p member). apply local_keywords. Qed.

  Definition hosted_keywords :=
    keyword_service tm signature (reserved_report err) m deferred_defaults
      (λ _ _, unsupported_keyword err).

  Theorem hosted_adapter shape f raw w out after :
    enter m (member_label member (Some shape)) f raw w out after <->
      keyword_adapter hosted_keywords (λ _, unsupported_keyword err) shape raw w out after.
  Proof.
    rewrite member_keywords /keyword_request /next_packet /keyword_adapter.
    destruct (unpack_arguments shape raw) as [[g args]|]; last done.
    rewrite /hosted_keywords /keyword_service.
    destruct (selected_packet tm signature w g args) as [q|]; last done.
    cbn [mbind option_bind]. unfold packet_request, cleanup, release_defaults, deferred_defaults.
    destruct (packet_plan q) as [[xs rest]|] eqn:Hplan.
    - setoid_rewrite (parameter_accepted _ _ _ _ _ Hplan).
      split; [by exists after|by intros (u & Hu & ->)].
    - setoid_rewrite (parameter_rejected _ _ _ Hplan).
      split.
      + intros [-> ->]. exists w. split; [by exists err|done].
      + by intros (u & (e & -> & -> & ->) & ->).
  Qed.

  Theorem installed_member (api : expression_runtime W Id) adapter shape :
    call_object api = call m ->
    (∀ xs w, select p adapter xs w = member_label member (Some shape)) ->
    provides_adapter api hosted_keywords adapter shape.
  Proof.
    intros Hcall Hselect f args <- w r u.
    rewrite Hcall (call_selected m _ _ _ _ (Hselect _ _)) hosted_adapter adapter_packed.
    done.
  Qed.
End Member.
