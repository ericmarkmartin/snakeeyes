From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Attributes Interop
  CallStack CallExecution NativeExamples NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame ExpressionExact
  FrameExact FrameMember ParticipantSum MemberInvocation MemberPath FlowPath ArgumentPath
  DescriptorPlan SavedGlobalModel GetterHeap GetterModel GetterProgram DoubleRead DoubleReadPaths.

Import Reads.

Lemma read_service first x n w r t :
  calls first 3 [x;n] w r t <-> fields first x n w r t.
Proof.
  apply (descriptor_entry access_model 7 15 (stack first)
    (nested_member (right_member (python first) access_service)
      (python_member dispatch (host first) access_native)) 3 x n w r t).
  done.
Qed.

Section Run.
  Variable first : bool.
  Local Notation frame := (bodies first).
  Local Notation member := (left_member (python first) access_service).
  Local Notation invoke := (calls first).

  Lemma pick_run a b w :
    effect_at (invoke 22 [a;b]) w (Returned (if first then a else b)) w.
  Proof.
    by apply (picker_path first access_api _ member dispatch access_native).
  Qed.

  Lemma echo_run d w : effect_at (invoke 8 [d]) w (Returned d) w.
  Proof.
    intros r t. have Hsel : dispatch 8 [d] w = NativeEntry Echo by done.
    rewrite /calls (call_selected (semantics first) _ _ _ _ Hsel).
    apply native_echo_run.
  Qed.

  Lemma getter_run d x c w :
    effect_at (invoke 4 [d;x;c]) w (access_answer d w) Replaced.
  Proof.
    intros r t.
    eapply iff_trans; first exact (reader_getter_path first access_api _ member dispatch access_native d x c w
      (access_answer 8 w) Replaced eq_refl (access_target_at w) r t).
    destruct w as [[|]|]; [done|apply echo_run|apply echo_run].
  Qed.

  Lemma operand_path picker read x mode w :
    expression_path (active first) table mode
      (body_locals (frame Both) [picker;read;x]) access w (invoke read [x;6]) w.
  Proof.
    apply (reader_operand_path first access_api (host first) dispatch access_native).
  Qed.

  Theorem two_requests picker read x w :
    ∀ r t, invoke 24 [picker;read;x] w r t <-> read_pair first picker read x w r t.
  Proof.
    by apply (two_read_path first access_api _ member dispatch access_native).
  Qed.
End Run.
