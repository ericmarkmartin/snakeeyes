From Stdlib Require Import ssreflect ZArith Setoid.
From stdpp Require Import list tactics.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Text Codecs Modules
  ImportCache CacheConfirmation CacheStatus RelativeNames ImportLevel.

Section Guard.
  Context {W A B O E : Type}.
  Variable release : O -> option E -> W -> W -> Prop.

  (* A continuation that cannot raise needs no exception cleanup
     guard. The guarded prefix still releases its argument on error. *)
  Lemma guard_prefix x (first : effect W A E) (next : A -> effect W B E) :
    (∀ a w e last, ¬ next a w (Raised e) last) ->
    ∀ w out last,
      on_error release x (chain first next) w out last ↔
      chain (on_error release x first) next w out last.
  Proof.
    intros Hnext w [b|e] last.
    - rewrite keep_success !chain_returned. done.
    - rewrite release_failure /cleanup chain_raised.
      split.
      + intros (mid & Hrun & Hdrop). apply chain_raised in Hrun as [H|H].
        * left. by exists mid.
        * destruct H as (a & u & _ & Ha). by exfalso; apply (Hnext _ _ _ _ Ha).
      + intros [H|(a & u & _ & Ha)].
        * destruct H as (mid & Hrun & Hdrop). exists mid. split; last done.
          apply chain_raised. by left.
        * by exfalso; apply (Hnext _ _ _ _ Ha).
  Qed.

  Lemma chain_prefix (first other : effect W A E) (next : A -> effect W B E) w out after :
    (∀ seen mid, first w seen mid ↔ other w seen mid) ->
    chain first next w out after ↔ chain other next w out after.
  Proof.
    intros H. unfold chain. f_equiv. intros seen. f_equiv. intros mid. by rewrite H.
  Qed.

  Definition drop_pair (a : O * O) := release_all release [a.1;a.2].
End Guard.

Section Import.
  Context {W O P E : Type}.
  Variable m : importer W O P E.
  Local Notation r := (resolution m).
  Local Notation reg := (registry r).
  Local Notation ops := (module_ops reg).
  Local Notation release := (release_value ops).
  Local Notation strings := (Codecs.strings (codec_ops ops)).

  Definition review key old :=
    chain (on_error (drop_pair release) (key,old) (read_again reg key old))
      (recheck reg old).

  Definition retry key (hit : option O) :=
    match hit with Some obj => succeed obj | None => load m key end.

  (* Keep the original module occurrence on identity. A different
     second hit is released before the original. Only a clean miss
     retries the load. *)
  Lemma review_exact key old w out after :
    confirm_or_load m key old w out after ↔
      chain (review key old) (retry key) w out after.
  Proof.
    unfold confirm_or_load, retry. apply chain_prefix. intros seen at_read.
    rewrite /review -(guard_prefix (drop_pair release) _ _ _ (recheck_no_error reg old)).
    destruct seen as [hit|e].
    - by rewrite !keep_success /read_again chain_assoc.
    - rewrite !release_failure /cleanup /read_again.
      f_equiv. intros mid. apply and_iff_compat_r. by rewrite chain_assoc.
  Qed.

  (* Instrumented implementations can expose changes to a ledger at
     both implicit reference increments. The public semantics records
     no intervening Python callback at either operation. *)
  Definition with_copy (copy : O -> effect W O E) key :=
    ImportLevel.trimmed m (chain (copy key) (λ abs,select m abs copy)).

  Definition direct_step := with_copy succeed.

  (* A plain absolute import takes an extra reference on the name,
     then another on the selected result. The corresponding succeed
     actions are observationally pure. Both temporary releases can
     change callback state. *)
  Theorem direct_exact key name globals locals w out after :
    payload strings w key = Some name -> name ≠ [] -> first_part name = None ->
    import_object m (Some key) globals locals None 0 w out after ↔
      direct_step key w out after.
  Proof.
    intros Htext Hne Hdot.
    have Hname : effect_at (checked_text r BadName key) w (Returned name) w.
    { intros result next. by rewrite /checked_text Htext. }
    unfold direct_step, with_copy, import_object, ImportLevel.trimmed.
    f_equiv. intros mid. apply and_iff_compat_r.
    rewrite (chain_at _ _ _ _ _ Hname).
    change (requested m key name globals 0) with (absolute m key name).
    destruct name as [|c tail]; first done.
    rewrite /absolute /select /choose /without_from.
    change (present r None) with (@None O). by rewrite Hdot.
  Qed.
End Import.
