From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata VectorArguments Evaluation.
From SnakeEyes.Palladium Require Import Expression ExpressionLower ExpressionFrame ParameterPlan
  ParameterCall.

Definition parameter_signature {Name Id} (spell : Name -> text) (only : nat)
    (b : expression_body Name Id) := Parameters (spell <$> formals b) only.

Section Frame.
  Context `{EqDecision Name} {Id : Type}.
  Variable spell : Name -> text.
  Variable only : nat.
  Variable b : expression_body Name Id.

  (* A successful assignment supplies exactly the arity accepted by
     the positional frame. Even repeated identities have independent
     local slots in declaration order. *)
  Lemma checked_frame q xs spare code :
    packet_layout (q : call_packet Id) = parameter_signature spell only b ->
    packet_plan q = Some (xs,spare) ->
    lower_return (body_layout b) (body_statement b) = Some code ->
    lower_frame b xs = Some code ∧ (body_locals b xs).*2 = body_inputs xs.
  Proof.
    intros Hlayout Hplan Hcode.
    destruct (argument_plan_exact _ _ _ _ _ Hplan) as [Hlen Hperm].
    apply argument_plan_iff in Hplan as [[Hnames _] _].
    rewrite Hlayout /parameter_signature /= length_fmap in Hlen.
    rewrite Hlayout /parameter_signature /= in Hnames.
    have Hunique : NoDup (formals b) by eapply NoDup_fmap_1.
    have Hlower : lower_frame b xs = Some code.
    { rewrite /lower_frame. case_decide; [done|naive_solver]. }
    split; first done. by apply (lower_frame_valid _ _ _ Hlower).
  Qed.
End Frame.

Section Examples.
  (* For this fixture only, two distinct keyword object identities
     stand for the second and third formal names. *)
  Local Notation first := (Metadata.ascii "first").
  Local Notation second := (Metadata.ascii "second").
  Local Notation third := (Metadata.ascii "third").
  Local Notation layout := (Parameters [first;second;third] 1).
  Local Notation packet xs kv := (Params (VectorArgs xs kv) [20;30] None None).

  Example swapped_keywords :
    argument_plan layout (packet [10] [(13,3);(12,2)]) [third;second] =
      Some ([10;2;3],[20;30]).
  Proof. reflexivity. Qed.

  Example skip_trailing_default :
    argument_plan layout (packet [10] [(13,20)]) [third] = Some ([10;20;20],[30]).
  Proof. reflexivity. Qed.

  Example reject_positional_name :
    argument_plan layout (packet [] [(11,10)]) [first] = None.
  Proof. reflexivity. Qed.

  Example reject_duplicate_spelling :
    argument_plan layout (packet [10] [(12,2);(99,2)]) [second;second] = None.
  Proof. reflexivity. Qed.

  Example reject_missing_parameter :
    argument_plan layout (packet [] []) [] = None.
  Proof. reflexivity. Qed.

  Example reject_extra_parameter :
    argument_plan layout (packet [1;2;3;4] []) [] = None.
  Proof. reflexivity. Qed.
End Examples.
