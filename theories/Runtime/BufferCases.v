From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs LongLiteral
  LongConversion LongInput LongCheck LongText BufferAccess BufferScope BufferSnapshot LongBuffer
  BufferSpelling BufferScene BufferProxy BufferCallbacks.
Require SnakeEyes.Runtime.RadixRoundTrip.

Local Notation result := (api_result nat nat).
Local Notation copy := (input_call byte_model (CopyBytes Bytes)).
Local Notation checked_bytes := (whole checked (ByteString saved)).
Local Notation prefix := LongInput.prefix.

Definition bytes k := letters k false.
Definition active k := granted (start k).
Definition copied k := emit (active k) Copied.
Definition parsed k := emit (copied k)
  (match k with Malformed => BufferScene.BadLiteral | Partial | HelperFailed => Helper | _ => Built end).
Definition worker k : result :=
  match k with
  | Malformed => Raised syntax_error
  | Partial => Returned provisional
  | HelperFailed => Raised worker_error
  | _ => Returned thirty_seven
  end.
Definition position k :=
  match k with Malformed => Some 0%nat | HelperFailed => None
  | _ => Some (length (prefix (bytes k))) end.

Definition answer k : result :=
  match k with
  | Refused => Raised BufferScene.type_error
  | OutOfMemory => Raised allocation_error
  | Malformed | Partial => Raised value_error
  | _ => worker k
  end.

Definition diagnosed k :=
  match k with
  | Malformed => emit (parsed k) (Invalid (firstn 200 (bytes k)) (Some syntax_error))
  | Partial => emit (emit (parsed k) (Dropped provisional None))
      (Invalid (firstn 200 (bytes k)) None)
  | _ => parsed k
  end.
Definition disposed k :=
  match k with
  | OutOfMemory => emit (active k) AllocationFailed
  | _ => emit (diagnosed k) (Dropped saved (pending (answer k)))
  end.
Definition final k :=
  match k with
  | Refused => emit (requested (start k)) Refusal
  | _ => finish (disposed k) (pending (answer k))
  end.

Lemma requested_source k :
  k <> Refused ->
  effect_at (acquire interface source 0) (start k) (Returned (record k)) (active k).
Proof. intros Hk. destruct k; try done; apply acquire_exact. Qed.

Lemma copied_source k :
  k <> OutOfMemory -> effect_at (copy (bytes k)) (active k) (Returned saved) (copied k).
Proof.
  intros Hk. have H := copy_known (bytes k) (active k).
  have Hc : has_copy (active k) = true by destruct k; done.
  have Hbytes : bool_decide (bytes k = visible (active k)) = true by apply bool_decide_eq_true.
  rewrite /duplicate Hc Hbytes in H.
  exact H.
Qed.

Lemma reads_large k :
  k = Partial \/ k = HelperFailed ->
  read_reply large (copied k) = ((worker k,position k),parsed k).
Proof.
  intros Hk. unfold read_reply. rewrite parses_large /computed /chosen calls_helper.
  destruct Hk as [->| ->]; last done.
  change (((Returned provisional,Some (length large)),parsed Partial) =
    ((worker Partial,Some (length (prefix (large ++ hidden)))),parsed Partial)).
  by rewrite prefix_large.
Qed.

Lemma worker_at k :
  read_reply (prefix (bytes k)) (copied k) = ((worker k,position k),parsed k).
Proof.
  destruct k; [done|done|done|done| |].
  - change (prefix (bytes Partial)) with (prefix (large ++ hidden)).
    rewrite prefix_large. apply reads_large. by left.
  - have Hz : ~ In 0%Z large.
    { unfold large. intros Hin. apply repeat_spec in Hin. discriminate. }
    change (prefix (bytes HelperFailed)) with (RadixRoundTrip.prefix large).
    rewrite (RadixRoundTrip.prefix_full large Hz). apply reads_large. by right.
Qed.

Lemma hidden_zero : In 0%Z (bytes Partial).
Proof. apply in_or_app. right. by left. Qed.

Lemma short_prefix : length (prefix (bytes Partial)) <> length (bytes Partial).
Proof. intros H. exact (proj2 (proj2 (prefix_length _) H) hidden_zero). Qed.

Lemma verified k out after :
  k <> Refused -> k <> OutOfMemory ->
  check checked (ByteString saved) (bytes k) (worker k) (position k) (parsed k) out after <->
    out = answer k /\ after = diagnosed k.
Proof.
  intros Hr Ha. destruct k; [done|done|done| | |done].
  - split.
    + by intros (e & -> & -> & ->).
    + intros [-> ->]. by exists value_error.
  - change (check checked (ByteString saved) (bytes Partial) (Returned provisional)
      (Some (length (prefix (bytes Partial)))) (parsed Partial) out after <->
      out = answer Partial /\ after = diagnosed Partial).
    rewrite /check /accept (proj2 (Nat.eqb_neq _ _) short_prefix).
    split.
    + by intros (last & -> & e & -> & -> & ->).
    + intros [-> ->]. exists (emit (parsed Partial) (Dropped provisional None)).
      split; first done. by exists value_error.
Qed.

Lemma parser_at k :
  k <> Refused -> k <> OutOfMemory ->
  effect_at (checked_bytes (bytes k)) (copied k) (answer k) (diagnosed k).
Proof.
  intros Hr Ha out after. rewrite -(verified k _ _ Hr Ha).
  have Hworker := worker_at k. split.
  - intros (first & written & mid & ready & Hrdr & -> & H).
    apply read_known in Hrdr. rewrite Hworker in Hrdr.
    destruct Hrdr as [[= -> ->] ->]. done.
  - intros H. exists (worker k),(position k),(parsed k),(parsed k). split; last done.
    apply read_known. by rewrite Hworker.
Qed.

Lemma copied_case k :
  k <> Refused -> k <> OutOfMemory ->
  effect_at (conversion source) (start k) (answer k) (final k).
Proof.
  intros Hr Ha. unfold conversion.
  eapply (export_at model source (start k) (record k) (active k) saved (bytes k)
    (copied k) (answer k) (diagnosed k) (disposed k)).
  - by apply requested_source.
  - exact (view_sampled (active k)).
  - by apply copied_source.
  - by apply parser_at.
  - intros last. destruct k; done.
  - intros last. destruct k; try done; apply (release_exact (disposed _) _ _).
Qed.

Theorem conversion_at k :
  effect_at (conversion source) (start k) (answer k) (final k).
Proof.
  destruct k; try by apply copied_case.
  - unfold conversion, from_export.
    eapply (refusal_at _ _ _ _ acquisition_error _ (requested (start Refused))).
    + exact (acquire_exact source (start Refused)).
    + done.
  - unfold conversion.
    eapply (export_copy_error model source (start OutOfMemory) (record OutOfMemory)
      (active OutOfMemory) (bytes OutOfMemory) allocation_error (disposed OutOfMemory)).
    + by apply requested_source.
    + exact (view_sampled (active OutOfMemory)).
    + exact (copy_known _ _).
    + exact (release_exact (disposed OutOfMemory) _).
Qed.

Lemma final_closed k : table (final k) = ∅.
Proof. by destruct k. Qed.

Definition seen_before := repeat 49%Z 8.
Definition seen_after : text := [50%Z;51%Z;52%Z;53%Z;54%Z;55%Z;56%Z;57%Z].

(* The worker sees the captured prefix. Only the later release
   notification sees the replacement digits and method. *)
Theorem partial_trace :
  firstn 8 (firstn 200 (bytes Partial)) = seen_before /\
  lookup (parsed Partial) = Some old_release /\
  lookup (diagnosed Partial) = Some new_release /\
  history (final Partial) =
    [Request;Acquired;Copied;Helper;Dropped provisional None;
     Invalid (firstn 200 (bytes Partial)) None;Dropped saved (Some value_error);
     Notify (Some new_release) seen_after (Some value_error);Closed].
Proof. rewrite !release_selected. done. Qed.

Example malformed_trace :
  history (final Malformed) =
    [Request;Acquired;Copied;BufferScene.BadLiteral;Invalid [255%Z] (Some syntax_error);
     Dropped saved (Some value_error);Notify (Some old_release) [255%Z] (Some value_error);
     Unraisable release_error;Closed].
Proof. reflexivity. Qed.

Example normal_trace :
  answer Good = Returned thirty_seven /\ payload thirty_seven = Some 37%Z /\
  history (final Good) =
    [Request;Acquired;Copied;Built;Dropped saved None;
     Notify (Some old_release) (bytes Good) None;Unraisable release_error;Closed].
Proof. done. Qed.

Example refusal_trace :
  answer Refused = Raised BufferScene.type_error /\
  history (final Refused) = [Request;Refusal].
Proof. done. Qed.

Example allocation_trace :
  answer OutOfMemory = Raised allocation_error /\
  history (final OutOfMemory) =
    [Request;Acquired;AllocationFailed;
     Notify (Some old_release) (bytes OutOfMemory) (Some allocation_error);Closed].
Proof. done. Qed.

Example helper_trace :
  answer HelperFailed = Raised worker_error /\
  history (final HelperFailed) =
    [Request;Acquired;Copied;Helper;Dropped saved (Some worker_error);
     Notify (Some old_release) seen_after (Some worker_error);Closed].
Proof. done. Qed.
