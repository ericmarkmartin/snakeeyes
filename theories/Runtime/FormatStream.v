From Stdlib Require Import List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Exception SavedIndicator
  Text Codecs StringBuffers SysObjects SysOutput.
Import ListNotations.
Local Open Scope Z_scope.

(* The Python write takes a length-bearing Unicode object. Only the
   fallback through fputs stops at the first zero byte. *)
Fixpoint c_prefix (bs : text) : text :=
  match bs with
  | [] => []
  | x :: tail => if Z.eqb x 0 then [] else x :: c_prefix tail
  end.

Lemma stop_at_zero xs ys :
  ~In 0 xs -> c_prefix (xs ++ 0 :: ys) = xs.
Proof.
  induction xs as [|x xs IH]; first by reflexivity.
  cbn [app In c_prefix]. intros Hnone.
  destruct (Z.eqb x 0) eqn:Hz.
  - apply Z.eqb_eq in Hz. subst x. now exfalso; apply Hnone; left.
  - f_equal. apply IH. intro H. apply Hnone. now right.
Qed.

Section Route.
  Context {W O B E : Type}.
  Variable m : output_model W O E.
  Variable buffers : buffer_model W O B E.
  Variable channel : stream.
  Local Notation tm := (Codecs.strings (StringBuffers.codecs buffers)).

  Definition fallback_bytes message :=
    chain (utf8_view buffers message)
      (fun pair => raw m channel (c_prefix (snd pair))).

  Definition try_file message file :=
    fallback m file (fun f => send m f message) (fallback_bytes message).

  Definition deliver message :=
    with_target m channel (try_file message).

  Definition display (make : effect W O E) :=
    chain make (fun msg => cleanup (SysObjects.release (sys m)) msg (deliver msg)).

  Definition output make := preserving (discard m) (display make).

  Lemma failed_before_lookup make w err mid saved :
    effect_at make w (Raised err) mid ->
    forall after, output make saved w after <-> discard m saved err mid after.
  Proof.
    intros Hfail. apply (restored_at _ _ _ _ (Raised err) mid).
    now apply chain_error_at.
  Qed.

  (* A previously cached UTF-8 view is reused without allocating
     or running an error handler. *)
  Lemma from_cache msg w s data ptr :
    payload tm w msg = Some s -> utf8_cache tm w msg = Some data ->
    location buffers UTF8View w msg = Some ptr ->
    forall out after, fallback_bytes msg w out after <->
      raw m channel (c_prefix data) w out after.
  Proof.
    intros Hs Hcache Hloc.
    apply (chain_at (utf8_view buffers msg)
      (fun pair => raw m channel (c_prefix (snd pair))) (ptr,data) w w).
    intros out after. unfold utf8_view. rewrite Hs Hcache. split.
    - intros (p & Hp & H & ->). assert (p = ptr) by congruence. now subst p.
    - intros [-> ->]. now exists ptr.
  Qed.

  Lemma cached_zero msg w s xs ys ptr :
    payload tm w msg = Some s -> utf8_cache tm w msg = Some (xs ++ 0 :: ys) ->
    location buffers UTF8View w msg = Some ptr -> ~In 0 xs ->
    forall out after, fallback_bytes msg w out after <->
      out = Returned tt /\ fputs m channel xs None w after.
  Proof.
    intros Hs Hcache Hloc Hxs out after.
    by rewrite (from_cache _ _ _ _ _ Hs Hcache Hloc) (stop_at_zero _ _ Hxs).
  Qed.

  (* On a strict conversion of an uncached lone surrogate the C
     write is skipped. Its failure survives until outer cleanup. *)
  Lemma no_strict_fallback msg w s :
    payload tm w msg = Some s -> utf8_cache tm w msg = None ->
    existsb surrogate s = true -> strict_handler (StringBuffers.codecs buffers) w UTF8 None ->
    forall out after, fallback_bytes msg w out after <->
      exists err, out = Raised err /\ utf8_view buffers msg w (Raised err) after.
  Proof.
    intros Hs Hcache Hbad Hstrict out after. split.
    - intros (r & mid & Hview & H).
      destruct (strict_surrogate buffers msg w s r mid Hs Hcache Hbad Hstrict Hview) as [e ->].
      destruct H as [-> ->]. now exists e.
    - intros (e & -> & H). now exists (Raised e),after.
  Qed.

  (* The older one-string contracts detach and restore the indicator
     in exactly the same way for both output styles. *)
  Lemma previous which pat arg saved w after :
    SysOutput.output m which channel pat arg saved w after <->
    preserving (discard m)
      (match which with Write => write_bytes m | Format => format_text m end channel pat arg)
      saved w after.
  Proof.
    rewrite cases. unfold SysOutput.output. split.
    - intros [H|H]; [left; now exists tt|now right].
    - intros [[[] H]|H]; [now left|now right].
  Qed.
End Route.
