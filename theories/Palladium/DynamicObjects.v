From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing
  Sequences Length Refinement Analysis Infer ReturnObject ReturnTyping
  FrameAnalysis FrameFacts ObjectSound ObjectMethods MethodEffect
  DynamicMethods DispatchPaths DynamicSound ObjectPaths.

Section Dispatch.
  Variable mode : precision.
  Variable limit : Z.
  Variable family : array_kind.
  Variable implementations : length_slot -> option (hook * Z).
  Variable keys : list length_slot.
  Local Notation known := (one_object_read (method_object_read mode limit family implementations)).

  (* Check the whole continuation with each selected implementation.
     In particular an invalid item read in a fallback branch cannot
     supply an object to the caller. *)
  Definition dynamic_object_read : object_step :=
    λ info rows visit,
      match known_slot info with
      | Some _ => known info rows visit
      | None =>
          dispatch_with merge_objects keys
            (λ k, known (Facts (stored_count info) (Some k)) rows visit)
            (one_object_read (primitive_object_read limit) info rows visit)
      end.
End Dispatch.

Section Sound.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable implementations : length_slot -> option (hook * Z).
  Local Notation active := (effectful_methods (sequence_model limit fault) fault implementations).
  Local Notation row xs info := (initial γ η x header family xs (known_slot info)).
  Local Notation context ys xs info := (receiver_env ys (row xs info)).
  Local Notation selected := (λ w : sequence_state Id, slots w !! sequence_class header).
  Local Notation known := (one_object_read (method_object_read mode limit family implementations)).
  Local Notation correct :=
    (object_paths_correct limit fault γ η δ x header family (invoke_length active)).

  Local Lemma receiver_present ys items info : context ys items info ≠ [].
  Proof. by destruct ys. Qed.

  Theorem dynamic_object_correct keys :
    covers_table keys implementations ->
    correct (dynamic_object_read mode limit family implementations keys).
  Proof.
    have Hsingle : correct known by apply one_object_path, method_object_correct.
    intros Htable ys items [n [k|]] rows zs body visit r Hcount Hrows Hread Hvisit.
    { exact (Hsingle ys items (Facts n (Some k)) rows zs body visit r Hcount Hrows Hread Hvisit). }
    refine (dispatch_object_sound active fault x γ η δ _ zs body selected implementations
      (λ key, context ys items (Facts n (Some key)))
      (λ key, known (Facts n (Some key)) rows visit)
      (one_object_read (primitive_object_read limit) (Facts n None) rows visit)
      keys r _ _ _ _ Htable _ _ Hread).
    - apply receiver_present.
    - intros. apply receiver_present.
    - intros. by rewrite !receiver_names.
    - intros key w Hk. rewrite !receiver_evidence /initial /evidence !big_sepL_singleton.
      by iIntros "[$ _]".
    - intros key a Ha.
      eapply (Hsingle ys items (Facts n (Some key)) rows zs body visit a Hcount Hrows Ha).
      intros Γ after changed updated measured b Hnames Hshape Hupdated Hop Hstep.
      eapply Hvisit; [by rewrite Hnames !receiver_names|exact Hshape|exact Hupdated|exact Hop|exact Hstep].
    - intros a Ha. eapply Hvisit; [apply guarded_names|exact Hcount|exact Hrows| |exact Ha].
      intros token. eapply operation_evidence.
      + exact (fallback_path limit fault γ η token x header family implementations 0 items n Hcount).
      + intros w. rewrite guarded_evidence; last apply receiver_present.
        by rewrite guarded_evidence; [rewrite receiver_evidence|].
      + done.
  Qed.
End Sound.
