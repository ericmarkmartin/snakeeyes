From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  CallStack Participants CallExecution OpenExecution LocalNative NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionExact
  FrameControl FrameSteps FrameExact LocalFrame ParticipantSum MemberRuns ServiceRegistration
  StackProgram KeywordPack KeywordExpression KeywordNative KeywordMember DefaultModel
  DefaultProgram.

Definition replace_identity (key : default_frame) :=
  match key with DefaultEcho => Some Echo | _ => None end.
Definition default_members := participant_sum default_python default_adapter.
Definition extension_dispatch := register_service default_dispatch replace_identity.
Definition default_extension := callbacks (W:=default_world) (reject_call 7).
Definition extension_program := mixed extension_dispatch default_members default_extension.
Definition extension_calls := stack_semantics extension_program.

Lemma extension_unary f xs w k :
  extension_dispatch f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  intros (key & Hsel & Hkey)%registered_extension.
  destruct key; try discriminate. by apply default_frame_shape in Hsel as [_ Hxs].
Qed.

(* The two bodies are independent of their surrounding call relation.
   Neither can reenter or mutate the graph, and each returns x itself. *)
Lemma replace_default_echo calls key name f xs w out u :
  default_dispatch f xs w = PythonFrame key -> replace_identity key = Some name ->
  (local_entry default_extension calls (Some name) f xs w out u <->
   local_entry default_python calls key f xs w out u).
Proof.
  intros Hsel Hname. destruct key; try discriminate. injection Hname as <-.
  apply default_frame_shape in Hsel as [_ [x ->]].
  rewrite entry_with_calls /default_extension /with_calls native_echo_run /default_python local_frame.
  have Hbody : effect_at (frame_execution (default_bodies DefaultEcho)
      (replace_calls default_api calls) [x]) w (Returned x) w.
  { apply exact_frame; first by eexists; reflexivity. apply exact_local. done. }
  by rewrite Hbody.
Qed.

Lemma replace_default_rejection calls f xs w out u :
  default_dispatch f xs w = OtherEntry ->
  (local_entry default_extension calls None f xs w out u <->
   local_entry default_adapter calls None f xs w out u).
Proof.
  intros _. rewrite fallback_with_calls /default_extension /with_calls native_external_run.
  change (reject_call 7 f xs w out u <-> local_run default_adapter calls (PrepareKeywords None xs) (w,None) out u).
  by rewrite /default_adapter local_keywords.
Qed.

Theorem extension_same_calls f xs w out u :
  call extension_calls f xs w out u <-> call default_calls f xs w out u.
Proof.
  exact (registered_calls default_dispatch replace_identity default_python default_adapter
    default_extension replace_default_echo replace_default_rejection f xs w out u).
Qed.

Definition adapter_member := nested_member (right_member default_python default_adapter)
  (python_member extension_dispatch default_members default_extension).
Definition extension_keywords :=
  hosted_keywords default_strings default_signature 7 extension_program.
Definition extension_api := replace_calls default_api (call extension_calls).

Lemma extension_site :
  provides_adapter extension_api extension_keywords 8 (site_shape call_site).
Proof.
  apply (installed_member default_strings default_signature 7 extension_program adapter_member);
    first done.
  intros xs w. apply registered_adapter. unfold default_dispatch. repeat case_bool_decide; naive_solver.
Qed.
