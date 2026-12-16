From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Text Codecs Modules
  ImportCache RelativeNames ImportLevel DirectImport ImportBytes CacheProgram CacheSurface
  CachePlain CacheProfile ImportSurface ImportRunner Accounted.

Record source (S Id : Type) := {
  callbacks : ImportSurface.callbacks S Id;
  decode_name : text -> S -> api_result Id Id * S;
  strict : S -> bool
}.
Arguments callbacks {S Id} _.
Arguments decode_name {S Id} _.
Arguments strict {S Id} _.

Section Inputs.
  Context {S : Type} `{Countable Id}.
  Variable b : source S Id.
  Local Notation c := (callbacks b).
  Local Notation p := (cache_ops c).
  Local Notation chars := (spelling c).
  Local Notation view := (plain_surface p chars).
  Local Notation disposed := (dispose p).

  (* Use the public callback-only cache. Only the UTF-8 decoding
     operation changes relative to the object import profile. *)
  Definition decoder := CacheSurface.codecs_for chars (λ s _ _,strict b s = true)
    (λ encoding errors,match encoding,errors with
      | UTF8,None => λ input,related (decode_name b input)
      | _,_ => λ _ _ _ _,False
      end).

  Definition module_view := CacheSurface.modules_for p view (CacheSurface.fields p view)
    decoder (λ _ _,None) (λ _ _,None) (λ _ _ _ _,False).

  Definition bytes_profile := ImportSurface.surface (CacheSurface.cache_for p view module_view)
    (λ key,related (notify c key)) (λ key,related (fetch c key)).

  Local Notation public := bytes_profile.
  Local Notation decode := (decode_call decoder UTF8 None).
  Local Notation request := (λ input,import_bytes public input None None None 0).

  Definition lawful :=
    ∀ input s key ready, decode_name b input s = (Returned key,ready) ->
      ∃ value, chars ready key = Some value ∧ valid_text value ∧
        (strict b s = true ∨ decodable UTF8 input -> encoding_matches UTF8 value input).

  Lemma decode_ok input :
    lawful -> implements (decode input) (decode_name b input).
  Proof.
    intros Hlaw s r t. split; first by intros [Hrun _].
    intros [-> ->]. split; first done.
    destruct (decode_name b input s) as [[key|e] ready] eqn:Hout; last done.
    destruct (Hlaw _ _ _ _ Hout) as (value & Htext & Hvalid & Hmatch).
    exists value. split; [by split|done].
  Qed.

  Definition allowed input s :=
    match decode_name b input s with
    | (Returned key,ready) =>
        ∃ value, chars ready key = Some value ∧ value ≠ [] ∧ first_part value = None
    | _ => True
    end.

  Lemma input_ok input s :
    lawful -> allowed input s ↔ direct_input public input s.
  Proof.
    intros Hlaw. have Hr := decode_ok input Hlaw s.
    unfold allowed. destruct (decode_name b input s) as [[x|e] t]; simpl in Hr.
    - split.
      + intros Hchars y u Hout. apply Hr in Hout as [[= ->] ->]. done.
      + intros Hvalid. apply (Hvalid x t). by apply Hr.
    - split; last done. intros _ y u Hout. apply Hr in Hout as [Hbad _]. discriminate.
  Qed.

  Definition run_bytes input :=
    EffectProgram.bind (decode_name b input)
      (λ key,cleanup_with disposed key (run_import c key)).

  Lemma runner_ok input :
    lawful -> implements (direct_bytes public input) (run_bytes input).
  Proof.
    intros Hlaw. apply EffectProgram.bind_ok; first exact (decode_ok _ Hlaw).
    intros key. apply EffectProgram.cleanup_ok. exact (import_ok c key).
  Qed.

  Theorem request_ok input s :
    lawful -> allowed input s ->
    effect_at (request input) s (run_bytes input s).1 (run_bytes input s).2.
  Proof.
    intros Hlaw Hallowed r t.
    rewrite (bytes_exact _ _ _ _ _ (proj1 (input_ok _ _ Hlaw) Hallowed)).
    apply runner_ok. done.
  Qed.

  Definition close (out : api_result Id Id) s :=
    match out with Returned x => dispose p x None s | Raised _ => s end.

  Lemma closed_ok input s out next r t :
    lawful -> allowed input s -> run_bytes input s = (out,next) ->
    close_request public input s r t ↔ r = out ∧ t = close out next.
  Proof.
    intros Hlaw Hallowed Hrun. pose proof (request_ok _ _ Hlaw Hallowed) as Hreq.
    rewrite Hrun in Hreq. simpl in Hreq. split.
    - intros (mid & Hcall & Hlast). apply Hreq in Hcall as [-> ->]. by destruct out.
    - intros [-> ->]. exists next. split; [by apply Hreq|by destruct out].
  Qed.

  (* In the counted view the extra decoded name survives through
     the object call, including frame trimming on a failed import. *)
  Definition with_name input :=
    chain (observe Some (decode_name b) (λ _,None) input)
      (λ key,cleanup (release_value (module_ops (profile p))) key
        (with_copy (counted c) retain key)).

  Theorem counted_ok input :
    accounted None Some (with_name input) (run_bytes input).
  Proof.
    apply (Accounted.bind_ok _ Some); first apply accounted_reply.
    intros key. apply Accounted.cleanup_ok. apply accounted_import.
  Qed.
End Inputs.
