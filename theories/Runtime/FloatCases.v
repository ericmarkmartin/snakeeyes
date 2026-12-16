From Stdlib Require Import ZArith List Bool ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text AsciiConversion
  DoubleText LongInput FloatWords FloatToken FloatInput FloatText FloatBuffer
  BufferAccess BufferSnapshot BufferKeep BufferSpelling BufferScene BufferProxy
  FloatScene FloatService.
Require SnakeEyes.Runtime.BufferCases.
Local Notation bytes := BufferCases.bytes.
Local Notation active := BufferCases.active.
Local Notation copied := BufferCases.copied.
Local Notation result := (api_result nat nat).
Local Open Scope nat_scope.

(* The same 6001-digit buffer and hidden tail as integer conversion.
   Avoid constructing a floating-point approximation or evaluating a
   quadratic reverse over the large spelling. *)
Lemma digits_run n : trim decimal_digit (repeat 49%Z n) = [].
Proof. by induction n. Qed.

Lemma large_scan : scan_input large = Scan Decimal (length large).
Proof.
  have Hd : split_digits large = (large,[]).
  { unfold split_digits,large. by rewrite digits_run Nat.sub_0_r firstn_all. }
  have Hs : decimal_suffix large = Some [].
  { rewrite /decimal_suffix Hd app_nil_r.
    have Hcount : (character_count (trim (Z.eqb 48) large) <=? 1000000000)%Z = true.
    { change ((character_count large <=? 1000000000)%Z = true).
      rewrite /character_count /large repeat_length. done. }
    rewrite Hcount. done. }
  have Hsign : LongLiteral.split_sign large = (false,large) by done.
  rewrite /scan_input /scan_suffix Hsign Hs. cbn [length]. by rewrite Nat.sub_0_r.
Qed.

Lemma read_large w :
  read large w = ((Returned (Token large),length large),w).
Proof. rewrite /read large_scan. cbn [consumed]. by rewrite firstn_all. Qed.

Lemma full_large : prefix large = large.
Proof.
  apply RadixRoundTrip.prefix_full. intros H. apply repeat_spec in H. done.
Qed.

Lemma plain_large : existsb (Z.eqb 95) large = false.
Proof.
  unfold large. generalize width. intros n. by induction n.
Qed.

Lemma unmarked_all k : marked (bytes k) = false.
Proof.
  destruct k; [done|done|done|done| |].
  - change (existsb (Z.eqb 95) (prefix (large ++ hidden)) = false).
    by rewrite prefix_large plain_large.
  - change (existsb (Z.eqb 95) (prefix large) = false).
    by rewrite full_large plain_large.
Qed.

Lemma trimmed_large : core large = large.
Proof.
  have Hl : left_trim large = large by done.
  have Hrev : rev large = large by apply rev_repeat.
  generalize dependent large. intros s Hl Hrev.
  rewrite /core /right_trim Hl Hrev. change (rev (left_trim s) = s).
  by rewrite Hl Hrev.
Qed.

Lemma reads_partial w :
  parse_reply source (bytes Partial) w = report source None w.
Proof.
  have Hl : left_trim (bytes Partial) = large ++ hidden by done.
  have Hp : prefix (left_trim (bytes Partial)) = large by rewrite Hl prefix_large.
  have Hlen : Nat.eqb (length (left_trim (bytes Partial))) 0 = false by done.
  have Hne : length large <> length (core (bytes Partial)).
  { intros He. have Hbound : (length (core (bytes Partial)) <=
      length (prefix (left_trim (bytes Partial))))%nat by rewrite Hp; exact (Nat.eq_le_incl _ _ (eq_sym He)).
    destruct (full_prefix _ Hbound) as [Hz _]. exact (Hz BufferCases.hidden_zero). }
  rewrite /parse_reply Hlen Hp read_large /dispatch. cbn [fst snd].
  by rewrite (proj2 (Nat.eqb_neq _ _) Hne).
Qed.

Lemma reads_unreserved w :
  parse_reply source (bytes HelperFailed) w =
    (Raised allocation_error,emit w AllocationFailed).
Proof.
  change (parse_reply source large w = (Raised allocation_error,emit w AllocationFailed)).
  have Hl : left_trim large = large by done.
  have Hlen : Nat.eqb (length large) 0 = false by done.
  have Hbox : boxable (Token large) = false by done.
  rewrite /parse_reply Hl Hlen full_large read_large. rewrite trimmed_large /dispatch.
  cbn [fst snd]. by rewrite Nat.eqb_refl /box_value Hbox.
Qed.

Definition outcome k : result :=
  match k with
  | Good => Returned thirty_seven
  | Refused => Raised type_error
  | OutOfMemory | HelperFailed => Raised allocation_error
  | Malformed => Raised worker_error
  | Partial => Raised value_error
  end.

Definition worked k :=
  let w := copied k in
  match k with
  | Malformed => rendered source (Some syntax_error) (emit w BadLiteral)
  | Partial => rendered source None w
  | HelperFailed => emit w AllocationFailed
  | _ => emit w Built
  end.

(* Refusal never owns a view. Copy failure owns a view but no bytes.
   Every other branch closes first, and releases the copied bytes last. *)
Definition final k :=
  match k with
  | Refused => emit (requested (start k)) Refusal
  | OutOfMemory => finish (emit (active k) AllocationFailed) (Some allocation_error)
  | _ =>
      let err := pending (outcome k) in
      emit (finish (worked k) err) (Dropped saved err)
  end.

Lemma scalar_at R k :
  k <> Refused -> k <> OutOfMemory ->
  effect_at (float_bytes (reader R) source (bytes k)) (copied k) (outcome k) (worked k).
Proof.
  intros Hg Hm. have He := unmarked R source _ (copied k) (unmarked_all k).
  destruct k; try contradiction; [exact He|exact He| |].
  - by rewrite reads_partial in He.
  - by rewrite reads_unreserved in He.
Qed.

Local Notation copied_view := (BufferSnapshot.snapshot BufferCallbacks.byte_model image).

Lemma copy_at k :
  k <> OutOfMemory ->
  effect_at (copied_view (record k)) (active k) (Returned (saved,bytes k)) (copied k).
Proof.
  intros Hk. exact (sampled_at BufferCallbacks.byte_model image (record k)
    (active k) (bytes k) (Returned saved) (copied k) (view_sampled (active k))
    (BufferCases.copied_source k Hk)).
Qed.

Lemma oom_at :
  effect_at (copied_view (record OutOfMemory)) (active OutOfMemory)
    (Raised allocation_error) (emit (active OutOfMemory) AllocationFailed).
Proof.
  exact (sampled_at BufferCallbacks.byte_model image (record OutOfMemory) (active OutOfMemory)
    (bytes OutOfMemory) (Raised allocation_error) (emit (active OutOfMemory) AllocationFailed)
    (view_sampled _) (BufferCallbacks.copy_known (bytes OutOfMemory) (active OutOfMemory))).
Qed.

Lemma after_work k :
  descriptor (worked k) = record k.
Proof. by destruct k. Qed.

Local Lemma mode_eq (a b : mode) : {a=b} + {a<>b}.
Proof. decide equality. Qed.

Theorem conversion_at R k :
  effect_at (read_float (model R) source) (start k) (outcome k) (final k).
Proof.
  rewrite selected /export_float. destruct (mode_eq k Refused) as [->|Hget].
  - exact (refused_at interface BufferCallbacks.byte_model image (refuse (exports R))
      (FloatBuffer.release (exports R)) (float_bytes (reader R)) source (start Refused)
      acquisition_error (requested (start Refused)) type_error (final Refused)
      (acquire_exact source (start Refused)) (λ _ _,iff_refl _)).
  - have Hg := BufferCases.requested_source k Hget.
    destruct (mode_eq k OutOfMemory) as [->|Hcopy].
    + exact (failed_copy_at interface BufferCallbacks.byte_model image (refuse (exports R))
        (FloatBuffer.release (exports R)) (float_bytes (reader R)) source (start OutOfMemory)
        (record OutOfMemory) (active OutOfMemory) allocation_error
        (emit (active OutOfMemory) AllocationFailed) (final OutOfMemory) Hg oom_at
        (release_exact _ _)).
    + eapply kept_at; first exact Hg.
      * exact (copy_at k Hcopy).
      * exact (scalar_at R k Hget Hcopy).
      * rewrite -(after_work k). exact (release_exact _ _).
      * by destruct k; try contradiction.
Qed.

Lemma final_closed k : table (final k) = ∅.
Proof. by destruct k. Qed.

Example still_registered :
  opened (worked Partial) = true /\ lookup (worked Partial) = Some new_release /\
  firstn 8 (visible (worked Partial)) = [50;51;52;53;54;55;56;57]%Z.
Proof. split; first done. split; last done. by rewrite release_selected. Qed.

Example partial_result :
  final Partial = Scene Partial false true true
    [Request;Acquired;Copied;BufferScene.Invalid (firstn 8 large) None;
     Notify (Some new_release) [50;51;52;53;54;55;56;57]%Z (Some value_error);
     Closed;Dropped saved (Some value_error)].
Proof. reflexivity. Qed.

Example failing_repr :
  final Malformed = Scene Malformed false true true
    [Request;Acquired;Copied;BadLiteral;BufferScene.Invalid [255%Z] (Some syntax_error);
     Notify (Some new_release) [255%Z] (Some worker_error);
     Unraisable release_error;Closed;Dropped saved (Some worker_error)].
Proof. reflexivity. Qed.
