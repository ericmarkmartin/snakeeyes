From Stdlib Require Import Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects Integral Boxing Interop CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionFrame ExpressionLower ExpressionLength FrameControl FrameSteps FrameStackRuns
  LengthSpecialize.

Section Specialize.
  Context `{EqDecision Name} {W Id : Type}.
  Variable body : expression_body Name Id.
  Variable known : length_snapshot Id.
  Local Notation table := (body_pool body).
  Local Notation stmt := (body_statement body).
  Local Notation fast := (specialize_length table known stmt).
  Definition specialize_frame := Body (code_identity body) (formals body) table fast.

  Lemma specialize_frame_accepts xs :
    is_Some (lower_frame body xs) <-> is_Some (lower_frame specialize_frame xs).
  Proof.
    unfold lower_frame. cbn [specialize_frame formals body_layout code_identity body_pool].
    case_decide as H; last done.
    have Hnames : (body_locals body xs).*1 = formals body.
    { rewrite /body_locals fst_zip; first done. rewrite /body_inputs length_fmap. lia. }
    have Hlower := specialization_lowers table (body_locals body xs) known stmt.
    by rewrite /frame_layout Hnames in Hlower.
  Qed.

  Variable api : expression_runtime W Id.
  Variable ints : integral_model W Id Id.
  Variable w : W.
  Hypothesis Hwrap : wrap_integer api = Boxing.box_integer ints.
  Hypothesis Hknown : length_evidence api ints known w.

  (* At the frame boundary only object results and exceptions can
     escape. This equivalence covers every positional call, including
     a lowering failure on either side, without requiring termination. *)
  Theorem specialized_frame_execution xs out after :
    frame_execution specialize_frame api xs w out after <->
    frame_execution body api xs w out after.
  Proof.
    have Hlower := specialize_frame_accepts xs.
    destruct (lower_frame body xs) as [code|] eqn:Hcode.
    - destruct (proj1 Hlower (ex_intro _ code eq_refl)) as [optimized Hopt].
      rewrite (frame_execution_source _ _ _ _ _ _ _ Hcode)
        (frame_execution_source _ _ _ _ _ _ _ Hopt).
      symmetry. by apply (specialization_source table (body_locals body xs) known stmt
        api ints w Hwrap Hknown).
    - unfold frame_execution. rewrite Hcode. split; last by intros (code & _ & Hbad & _).
      intros (optimized & _ & Hopt & _). destruct (proj2 Hlower (ex_intro _ optimized Hopt))
        as [code Hbad]. discriminate.
  Qed.

  (* Raw scalar returns are also compared in the standalone machine.
     The constructor must make progress on every reachable size. *)
  Theorem specialized_frame_safe xs code optimized post :
    lower_frame body xs = Some code -> lower_frame specialize_frame xs = Some optimized ->
    can_box_lengths api ints ->
    (adequate (Λ:=expression_machine api table (body_inputs xs)) NotStuck
       (Evaluating [] code) (w,None) post <->
     adequate (Λ:=expression_machine api table (body_inputs xs)) NotStuck
       (Evaluating [] optimized) (w,None) post).
  Proof.
    intros Hcode Hopt Hbox.
    destruct (lower_frame_valid _ _ _ Hcode) as (_ & _ & _ & Hinputs & Hstmt).
    destruct (lower_frame_valid _ _ _ Hopt) as (_ & _ & _ & _ & Hfast).
    rewrite -Hinputs. exact (specialization_safe table (body_locals body xs) known stmt api ints
      w Hwrap Hknown code optimized Hstmt Hfast post Hbox).
  Qed.
End Specialize.

Section Stack.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).

  (* The nested calls in the original statement run on exactly this
     stack. This local rule does not equate arbitrary callees from two
     different linked programs. *)
  Theorem specialized_entry key f xs w out after body known ints :
    bodies key = specialize_frame body known ->
    wrap_integer api = Boxing.box_integer ints ->
    length_evidence actual ints known w ->
    enter m (PythonFrame key) f xs w out after <->
    frame_execution body actual xs w out after.
  Proof.
    intros Hbody Hwrap Hknown. rewrite executed_python Hbody.
    by apply (specialized_frame_execution body known actual ints).
  Qed.
End Stack.
