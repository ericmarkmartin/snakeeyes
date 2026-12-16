From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace PathConversion
  PathGraph PathCodec PathRun.

(* Independent tables of outcomes and chronological events. A release
   records the indicator at that point, without assuming finalization
   when a traceback or another reference can still retain the object. *)
Definition switched k := match k with Missing | Disabled => false | _ => true end.
Definition answer k : api_result nat nat :=
  match k with
  | GetterError | Missing | Disabled | Invalid => Raised type_error
  | BodyError => Raised body_error
  | StringResult => Returned escaped_text
  | BytesResult => Returned escaped_bytes
  | TextZero => Returned nul_text
  | BytesZero => Returned nul_bytes
  | CannotEncode => Returned invalid_text
  end.
Definition trace k :=
  match k with
  | Missing | Disabled => [Report MissingMethod None]
  | GetterError => [Bind original; Report MissingMethod (Some lookup_error)]
  | BodyError => [Bind original; Invoke captured; Release captured (Some body_error)]
  | Invalid => [Bind original; Invoke captured; Release captured None;
      Report InvalidResult None; Release wrong (Some type_error)]
  | _ => [Bind original; Invoke captured; Release captured None]
  end.
Definition reached k := Scene k (switched k) (trace k).

Definition output kind k :=
  match k with
  | TextZero | BytesZero => Raised value_error
  | StringResult | BytesResult =>
      Returned (match kind with TextPath => escaped_text | BytesPath => escaped_bytes end)
  | CannotEncode =>
      match kind with BytesPath => Raised codec_error | TextPath => Returned invalid_text end
  | _ => answer k
  end.
Definition zero_error kind y :=
  [Report (EmbeddedNUL kind) None; Release y (Some value_error)].
Definition converted_events kind k :=
  match kind,k with
  | BytesPath,StringResult => [Transcode BytesPath; Release escaped_text None]
  | TextPath,BytesResult => [Transcode TextPath; Release escaped_bytes None]
  | BytesPath,TextZero => [Transcode BytesPath; Release nul_text None] ++ zero_error BytesPath nul_bytes
  | TextPath,BytesZero => [Transcode TextPath; Release nul_bytes None] ++ zero_error TextPath nul_text
  | TextPath,TextZero => zero_error TextPath nul_text
  | BytesPath,BytesZero => zero_error BytesPath nul_bytes
  | BytesPath,CannotEncode => [Transcode BytesPath; Release invalid_text (Some codec_error)]
  | _,_ => []
  end.
Definition finished kind k := Scene k (switched k) (trace k ++ converted_events kind k).

Theorem first_call k :
  effect_at (PathConversion.resolve model receiver) (start k) (answer k) (reached k).
Proof.
  have Htable : resolver receiver (start k) = (answer k,reached k).
  { by destruct k; vm_compute. }
  have H := resolve_exact receiver (start k). by rewrite Htable in H.
Qed.

Theorem converted_call kind k :
  effect_at (convert model kind receiver) (start k) (output kind k) (finished kind k).
Proof.
  have Htable : execute kind receiver (start k) = (output kind k,finished kind k).
  { by destruct kind,k; vm_compute. }
  have H := convert_exact kind receiver (start k). by rewrite Htable in H.
Qed.

(* The original descriptor and the instance-side shadow remain in the
   graph. The newly installed class member takes priority on reentry. *)
Definition next w := Scene (policy w) true
  (history w ++ [Bind replacement; Invoke current; Release current None]).
Theorem next_call w :
  swapped w = true ->
  effect_at (PathConversion.resolve model receiver) w (Returned new_text) (next w).
Proof.
  destruct w as [k b history]. simpl. intros ->.
  have Htable : resolver receiver (Scene k true history) =
      (Returned new_text,next (Scene k true history)).
  { rewrite /resolver /special /find read_receiver /= /next /=.
    change ((@Returned nat nat new_text, Scene k true
      (((history ++ [Bind replacement]) ++ [Invoke current]) ++ [Release current None])) =
      (Returned new_text, next (Scene k true history))).
    by rewrite -!app_assoc. }
  have H := resolve_exact receiver (Scene k true history). by rewrite Htable in H.
Qed.
