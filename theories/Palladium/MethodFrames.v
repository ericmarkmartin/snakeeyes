From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Length.
From SnakeEyes.Palladium Require Import Language Sequences Length Initialization
  Named Analysis Infer InferAdequacy ReturnObject FrameSafety NamedFrames FrameAnalysis
  FrameFacts FrameAnalysisSafety MethodEffect DynamicMethods DynamicSound DynamicObjects.

(* Both frames dispatch through the same method table. An arbitrary
   live result may be inspected, but its class and mutable payload
   are unknown. This profile enables method calls on published rows. *)
Definition inspect_method_frames {Name} `{EqDecision Name}
    mode limit family (table : method_table) :=
  analyze_linked_paths (Name := Name) mode family
    (dynamic_object_read mode limit family (table_lookup table) table.*1) None
    (λ kind, dynamic_read mode limit kind (table_lookup table) table.*1).

Section Safety.
  Context `{Countable Id, EqDecision Name}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable name arg : Name.
  Variable table : method_table.
  Local Notation base := (sequence_model limit fault).
  Local Notation active := (effectful_methods base fault (table_lookup table)).
  Local Notation machine := (named_linked_machine (Name := Name) active).
  Local Notation start := (sequence_start h x header family items).
  Local Notation info := (starting_facts items).
  Local Notation go body next := (apply_named [(name,x)] body arg next).
  Hypothesis closed : heap_closed h.
  Hypothesis receiver : object_at h x (sequence_record header (Published family items)).
  Hypothesis reserved : live h fault.

  Theorem method_frames_report body next rows r (φ : outcome Id -> Prop) :
    item_marks x items rows ->
    inspect_method_frames mode limit family table name arg info rows body next = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := machine) NotStuck (go body next) (inl ((start,None),None))
      (caller_exit objects (λ out _, φ out)).
  Proof.
    apply (linked_paths_sound mode limit fault h x header family items name arg
      closed receiver reserved (invoke_length active)
      None (λ kind, dynamic_read mode limit kind (table_lookup table) table.*1)
      (dynamic_object_read mode limit family (table_lookup table) table.*1)).
    - intros γ η δ. apply dynamic_object_correct, table_complete.
    - intros γ η ε Γ i summary Hi Hread. discriminate.
    - intros γ η ε y hdr kind. apply dynamic_read_correct, table_complete.
  Qed.

  Corollary inspect_method_frames_sound body next r :
    inspect_method_frames mode limit family table name arg info (Some (alias_bits x items)) body next =
      Some r ->
    adequate (Λ := machine) NotStuck (go body next) (inl ((start,None),None))
      (caller_exit objects (λ out _, admits fault r out)).
  Proof.
    intros Hr. eapply method_frames_report; [|exact Hr|done]. by apply exact_marks.
  Qed.
End Safety.
