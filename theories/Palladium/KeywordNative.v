From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text VectorArguments Evaluation
  Interop CallStack Participants.
From SnakeEyes.Palladium Require Import KeywordPack KeywordDynamic ParameterCall.

Section Requests.
  Context {W Id : Type}.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (ParameterPlan.parameter_layout * list Id).
  Local Notation selected := (selected_packet tm signature).

  (* A small native participant with a reserved error for unsupported
     calls. In this profile a release removes the private roots and
     defers collection. Unrecognized signatures never dispatch. *)
  Definition next_packet w shape raw :=
    match shape with
    | None => None
    | Some tag =>
        match unpack_arguments tag raw with
        | Some (f,args) => selected w f args
        | None => None
        end
    end.

  Definition packet_request (q : call_packet Id) :=
    match packet_plan q with
    | Some (ordered,_) => Some (packet_function q,ordered)
    | None => None
    end.
  Definition keyword_request w shape raw :=
    next_packet w shape raw ≫= packet_request.

  Lemma requests_exact w shape raw f xs :
    keyword_request w shape raw = Some (f,xs) <->
    ∃ args q rest,
      shape = Some (shape_of args) ∧ raw = pack_arguments f args ∧
      selected w f args = Some q ∧ packet_plan q = Some (xs,rest).
  Proof.
    split.
    - unfold keyword_request, next_packet. destruct shape as [tag|]; last done.
      destruct (unpack_arguments tag raw) as [[g args]|] eqn:Hu; last done.
      apply unpack_exact in Hu as [-> ->].
      destruct (selected w g args) as [q|] eqn:Hq; last done.
      cbn [mbind option_bind]. unfold packet_request.
      destruct (packet_plan q) as [[ys rest]|] eqn:Hplan; last done.
      intros [= <- <-]. have [_ [-> _]] := proj1 (selected_exact _ _ _ _ _ _) Hq.
      by exists args,q,rest.
    - intros (args & q & rest & -> & -> & Hq & Hplan).
      rewrite /keyword_request /next_packet unpack_packed Hq.
      cbn [mbind option_bind]. unfold packet_request. rewrite Hplan.
      have [_ [-> _]] := proj1 (selected_exact _ _ _ _ _ _) Hq. done.
  Qed.
End Requests.

Inductive keyword_control (Id : Type) :=
  | PrepareKeywords (shape : option keyword_shape) (raw : list Id)
  | ForwardKeywords (out : api_result Id Id).
Arguments PrepareKeywords {Id} _ _.
Arguments ForwardKeywords {Id} _.

Section Steps.
  Context {W Id : Type}.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (ParameterPlan.parameter_layout * list Id).
  Variable err : Id.
  Local Notation control := (keyword_control Id).
  Local Notation signal := (command Id Id control unit).

  Definition keyword_command w shape raw : signal :=
    match keyword_request tm signature w shape raw with
    | None => Respond (Raised err)
    | Some (f,xs) => Request f xs tt
    end.
  Inductive keyword_step : control -> W * option Id -> signal -> W -> Prop :=
    | StartKeywords w shape raw :
        keyword_step (PrepareKeywords shape raw) (w,None) (keyword_command w shape raw) w
    | EndKeywords out w :
        keyword_step (ForwardKeywords out) (w,pending out) (Respond out) w.

  Definition keyword_participant : participant W Id Id (option keyword_shape) control unit :=
    Participant (λ shape _, PrepareKeywords shape) keyword_step (λ _, ForwardKeywords).
End Steps.
