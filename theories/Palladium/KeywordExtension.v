From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl ParticipantSum
  ExpressionProduct ParameterPlan KeywordPack
  KeywordDynamic KeywordNative ParticipantExtension.

(* All text observations use the public projection. Reuse exactly
   the string payload, including embedded NUL and surrogate values. *)
Definition extend_text {W Id E} (S : Type) (tm : text_model W Id E)
    : text_model (W * S) Id E :=
  {| payload v := payload tm v.1;
     exact_string v := exact_string tm v.1;
     utf8_cache v := utf8_cache tm v.1;
     utf8_cache_plain v := utf8_cache_plain tm v.1;
     make_text text := extend_effect (make_text tm text);
     fail_text kind v e u := fail_text tm kind v.1 e u.1 ∧ u.2 = v.2;
     xid_start := xid_start tm;
     xid_continue := xid_continue tm |}.

Section Adapter.
  Context {W Id : Type}.
  Variable S : Type.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Local Notation extended := (extend_text S tm).
  Local Notation lifted := (λ v : W * S, signature v.1).

  Lemma extended_spellings keys v :
    exact_spellings extended v keys = exact_spellings tm v.1 keys.
  Proof.
    induction keys as [|x keys IH]; first done.
    cbn [exact_spellings]. by rewrite IH.
  Qed.

  Lemma extended_keyword_request shape raw v :
    keyword_request extended lifted v shape raw = keyword_request tm signature v.1 shape raw.
  Proof.
    unfold keyword_request, next_packet. destruct shape as [tag|]; last done.
    destruct (unpack_arguments tag raw) as [[f args]|]; last done.
    by rewrite /selected_packet extended_spellings.
  Qed.

  Lemma extension_adapter err :
    participant_extension fst same_private (keyword_participant tm signature err)
      (keyword_participant extended lifted err).
  Proof.
    constructor; try done. intros c [w i] e op [u j]. cbn [move keyword_participant fst].
    unfold same_private. cbn [snd]. split.
    - inversion 1; subst; split; try done.
      + rewrite /keyword_command extended_keyword_request. constructor.
      + constructor.
    - intros [H ->]. inversion H; subst u; subst.
      + have Hcmd : keyword_command extended lifted err (w,i) shape raw =
          keyword_command tm signature err w shape raw
          by rewrite /keyword_command extended_keyword_request.
        rewrite -Hcmd. constructor.
      + constructor.
  Qed.
End Adapter.

Definition frame_services `{EqDecision Name} {W Id L : Type}
    (api : expression_runtime W Id) (bodies : L -> expression_body Name Id)
    (tm : text_model W Id Id) (signature : W -> Id -> option (parameter_layout * list Id))
    (err : Id) :=
  participant_sum (frame_participant api bodies) (keyword_participant tm signature err).

Lemma extension_frame_services `{EqDecision Name} {W Id L : Type} (S : Type)
    (api : expression_runtime W Id) (bodies : L -> expression_body Name Id)
    (tm : text_model W Id Id) (signature : W -> Id -> option (parameter_layout * list Id))
    (err : Id) :
  participant_extension fst same_private (frame_services api bodies tm signature err)
    (frame_services (extend_expression S api) bodies (extend_text S tm)
      (λ v, signature v.1) err).
Proof.
  apply (extension_members _ _ _ _ (extension_frame S api bodies)).
  apply extension_adapter.
Qed.
