From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Analysis Infer ReturnObject ReturnTyping FrameAnalysis FrameFacts Refinement InferSound
  Named Lowering MethodEffect MethodInfer MethodSound ObjectSound.

Definition primitive_object_read limit : object_reader :=
  λ info rows, Some (info,rows,measure limit info).

Definition method_object_read mode limit family implementations : object_reader :=
  λ info rows, (λ '(f,r), (update_facts mode f info,rows_after mode f rows,r))
    <$> method_effect limit family implementations info.

Definition analyze_object_methods mode limit family implementations :=
  analyze_object_with mode family (method_object_read mode limit family implementations).

Definition inspect_object_methods {Name} `{EqDecision Name}
    mode limit family implementations (name : Name) info rows body :=
  match lower [name] [] body with
  | Some c => analyze_object_methods mode limit family implementations info rows c
  | None => None
  end.

Section Soundness.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable implementations : length_slot -> option (hook * Z).
  Local Notation base := (sequence_model limit fault).
  Local Notation active := (effectful_methods base fault implementations).
  Local Notation correct m := (object_read_correct limit fault γ η x header family (invoke_length m)).

  Lemma primitive_object_correct : correct base (primitive_object_read limit).
  Proof.
    intros items info rows changed updated measured Hcount Hrows [= <- <- <-].
    exists items. split; first done. split; first done.
    intros token. exact (primitive_operation limit fault γ η token x header family 0 items info Hcount).
  Qed.

  (* Use the same method-effect judgment as the scalar analyzer.
     The row marks follow the callback on the normal path. *)
  Lemma method_object_correct : correct active (method_object_read mode limit family implementations).
  Proof.
    intros items info rows changed updated measured Hcount Hrows. rewrite /method_object_read.
    destruct (method_effect _ _ _ _) as [[f r]|] eqn:Hstep; last discriminate.
    intros [= <- <- <-]. exists (next_items f x items).
    split; first by apply update_count. split; first by apply marks_after.
    intros token. exact (method_effect_correct mode limit fault γ η token x header
      family implementations 0 items info f r Hcount Hstep).
  Qed.

  Theorem object_methods_typed items info rows body r :
    item_marks x items rows -> predicts_count items (stored_count info) ->
    analyze_object_methods mode limit family implementations info rows body = Some r ->
    object_typed active γ δ objects (sequence_extra fault γ η)
      (initial γ η x header family items (known_slot info)) [] body (tracked_result fault x γ η r).
  Proof.
    exact (analyze_object_with_sound mode limit fault γ η δ x header family
      (invoke_length active) _ items info rows body r method_object_correct).
  Qed.
End Soundness.
