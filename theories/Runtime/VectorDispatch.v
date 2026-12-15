From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Calls Methods VectorArguments VectorCall
  CallDispatch.

Section Dispatch.
  Context `{Countable Id} {W Slot Key E : Type}.
  Variable base : vector_model W Id Key Slot E.
  Variable plan : application_plan W Id (vector_args Id) E.
  Local Notation model := (calls base).
  Local Notation slots := (methods base).
  Local Notation classic := (vector_function slots (keyword_call base)).
  Local Notation apply := (evaluate_call model plan classic).

  (* Both the positional path and keyword path use the same selector.
     Named calls read the callable first, so their dispatch sees the
     world that lookup left behind. *)
  Definition vector_methods : method_model W Id Slot E := {|
    method_attrs := method_attrs slots;
    direct_plan := direct_plan slots;
    call_function := λ f xs, apply f (VectorArgs xs []);
    drop_target := drop_target slots
  |}.

  Definition install_vector_calls : vector_model W Id Key Slot E := {|
    calls := model;
    methods := vector_methods;
    name_key := name_key base;
    lookup_method := lookup_method base;
    keyword_call := apply
  |}.

  Lemma frame_application f a :
    vector_function vector_methods (keyword_call install_vector_calls) f a = apply f a.
  Proof. destruct a as [xs [|pair kw]]; done. Qed.

  Lemma vector_installed_exact f a w out after :
    direct install_vector_calls f a w out after <->
    evaluate_call model plan (direct base) f a w out after.
  Proof.
    rewrite /direct (frame_application f a) /evaluate_call /call_choice.
    change (dispatch (calls install_vector_calls) w f) with (dispatch model w f).
    destruct (dispatch model w f) eqn:Hroute; last first.
    { by rewrite /= Hroute. }
    all: match type of Hroute with _ = ?r => destruct (select_call plan r w f), out end;
      rewrite /= ?Hroute; intuition discriminate.
  Qed.

  Lemma installation_ready kind :
    ready install_vector_calls kind = ready base kind.
  Proof. done. Qed.
End Dispatch.
