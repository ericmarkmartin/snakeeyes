From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Text Codecs Modules
  ImportCache RelativeNames ImportLevel DirectImport.

Section Direct.
  Context {W O P E : Type}.
  Variable m : importer W O P E.
  Local Notation ops := (module_ops (registry (resolution m))).
  Local Notation codecs := (codec_ops ops).
  Local Notation decode := (decode_call codecs UTF8 None).
  Local Notation request := (λ input,import_bytes m input None None None 0).

  (* A failing decoder always qualifies. A successful decoder must give
     a nonempty, undotted name in its output world, which may reflect
     arbitrary effects of a registered error handler. *)
  Definition direct_input input w :=
    ∀ key ready, decode input w (Returned key) ready ->
      ∃ s, payload (strings codecs) ready key = Some s ∧ s ≠ [] ∧ first_part s = None.

  Definition direct_bytes input :=
    chain (decode input) (λ key,cleanup (release_value ops) key (direct_step m key)).

  Lemma bytes_exact input w out last :
    direct_input input w ->
    request input w out last ↔ direct_bytes input w out last.
  Proof.
    intros Hvalid. split; intros ([key|e] & ready & Hdecode & Hthen).
    - exists (Returned key),ready. split; first done.
      destruct (Hvalid _ _ Hdecode) as (s & Htext & Hne & Hplain).
      destruct Hthen as (mid & Hrun & Hdrop). exists mid. split; last done.
      by apply (direct_exact m key s None None _ _ _ Htext Hne Hplain).
    - by exists (Raised e),ready.
    - exists (Returned key),ready. split; first done.
      destruct (Hvalid _ _ Hdecode) as (s & Htext & Hne & Hplain).
      destruct Hthen as (mid & Hrun & Hdrop). exists mid. split; last done.
      by apply (direct_exact m key s None None _ _ _ Htext Hne Hplain).
    - by exists (Raised e),ready.
  Qed.

  (* The indicator client releases a successful import exactly once.
     An exception leaves no ordinary object occurrence to release. *)
  Definition close_request input w out after :=
    ∃ mid, request input w out mid ∧
      match out with
      | Returned x => release_value ops x None mid after
      | Raised _ => after = mid
      end.

  Lemma decode_failure input w e after :
    effect_at (decode input) w (Raised e) after ->
    effect_at (request input) w (Raised e) after.
  Proof. apply chain_error_at. Qed.
End Direct.
