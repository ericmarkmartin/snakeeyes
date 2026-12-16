From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text VectorArguments Evaluation Interop
  CallStack Participants CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import ParameterPlan ParameterCall ParameterReport
  KeywordPack KeywordExpression KeywordDynamic KeywordNative Expression ParticipantSum MemberRuns.
From SnakeEyes.Palladium Require Export KeywordMember.

Section Runs.
  Context {W Id Frame A B : Type}.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Variable err : Id.
  Variable choose : Id -> list Id -> W -> destination Frame keyword_shape.
  Variable python : participant W Id Id Frame A B.
  Local Notation native := (keyword_participant tm signature err).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Local Notation run c := (body_run p (inr c)).
  Local Notation request := (keyword_request tm signature).
  Local Notation member := (native_member choose python native).

  Definition fixed_keywords :=
    keyword_service tm signature (reserved_report err) m deferred_defaults
      (λ _ _, unsupported_keyword err).

  Lemma forward_keywords w r out after :
    run (ForwardKeywords r) (w,pending r) out after <-> out = r ∧ after = w.
  Proof.
    rewrite program_local (member_runs member). apply local_forward_keywords.
  Qed.

  Lemma run_keywords w shape raw out after :
    run (PrepareKeywords shape raw) (w,None) out after <->
    match request w shape raw with
    | Some (f,xs) => call m f xs w out after
    | None => out = Raised err ∧ after = w
    end.
  Proof.
    rewrite program_local (member_runs member). apply local_keywords.
  Qed.

  Lemma enter_keywords shape f raw w out after :
    enter m (NativeEntry shape) f raw w out after <->
    keyword_adapter fixed_keywords (λ _, unsupported_keyword err) shape raw w out after.
  Proof. apply (hosted_adapter tm signature err p member shape f raw). Qed.

  Lemma other_keywords f raw w out after :
    enter m OtherEntry f raw w out after <-> out = Raised err ∧ after = w.
  Proof. apply (run_keywords w None raw). Qed.

  (* Registration is the evidence that the hidden site constant
     reaches the adapter. User globals carry no such guarantee. *)
  Theorem installed_keywords (api : expression_runtime W Id) adapter shape :
    call_object api = call m ->
    (∀ xs w, choose adapter xs w = NativeEntry shape) ->
    provides_adapter api fixed_keywords adapter shape.
  Proof. apply (installed_member tm signature err p member). Qed.
End Runs.
