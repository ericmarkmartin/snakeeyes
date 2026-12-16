From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace GraphEdit Text Codecs Integral LongLiteral
  LongConversion LongInput LongCheck LongText BufferAccess BufferSnapshot LongBuffer
  BufferSpelling BufferScene BufferProxy.

Local Notation result := (api_result nat nat).
Local Notation answer := (result * option nat)%type.

(* The finite pool reserves a copy of each possible source image.
   An unreserved request takes the allocation-failure exit. *)
Definition saved_id w := if mutated w then updated else saved.
Definition copied_bytes w x :=
  if Nat.eqb x updated then Some (letters (policy w) true) else
  if Nat.eqb x saved then Some (letters (policy w) false) else None.

Definition has_copy w := match policy w with OutOfMemory => false | _ => true end.
Definition duplicate (data : text) w : result * scene :=
  if has_copy w && bool_decide (data = visible w) then
    (Returned (saved_id w),emit w Copied)
  else (Raised allocation_error,emit w AllocationFailed).

Definition no_text : text_model scene nat nat.
Proof.
  refine {| Text.payload := λ _ _, None;
    exact_string := λ _ _, false; utf8_cache := λ _ _, None;
    make_text := λ _ _ _ _, False; fail_text := λ _ _ _ _, False;
    xid_start := λ _, false; xid_continue := λ _, false |}.
  done.
Defined.

Definition byte_model : codec_model scene nat nat := {|
  strings := no_text;
  Codecs.buffer := λ k, match k with Bytes => copied_bytes | ByteArray => λ _ _,None end;
  strict_handler := λ _ _ _, False;
  encode_effect := λ _ _ _ _ _ _, False;
  decode_effect := λ _ _ _ _ _ _, False;
  copy_effect := λ k data w out after, k = Bytes ∧ (out,after) = duplicate data w
|}.

Lemma copy_known data w :
  effect_at (input_call byte_model (CopyBytes Bytes) data) w
    (duplicate data w).1 (duplicate data w).2.
Proof.
  intros out after. split.
  - intros [[_ He] _]. by rewrite -He.
  - intros [-> ->]. split; first by split; last destruct (duplicate data w).
    unfold duplicate. destruct (has_copy w && bool_decide (data = visible w)) eqn:H; last done.
    apply andb_true_iff in H as [_ H]. apply bool_decide_eq_true in H as ->.
    unfold saved_id, visible. by destruct (mutated w).
Qed.

Local Open Scope Z_scope.

Definition large_value := 2 ^ 146.
Definition payload x :=
  if Nat.eqb x thirty_seven then Some 37 else
  if Nat.eqb x provisional then Some large_value else None.

Definition integers : integral_model scene nat nat := {|
  integer_payload := λ _,payload;
  invoke_index := λ _ _ _ _, False;
  raise_integer := λ _ _ _ _, False;
  build_int := λ _ _ _ _, False;
  exact_integer := λ _ x, x = thirty_seven;
  boolean := λ _, thirty_seven
|}.

(* The external worker writes to the original buffer. A provisional
   subclass is permitted because the helper is untrusted. The small
   decimal path is backed by the exact integer in the reserved pool. *)
Definition computed lit w : api_result Z nat * scene :=
  let oom := (Raised allocation_error,emit w AllocationFailed) in
  if negative lit then oom else
  if uses_helper true lit then
    match policy w with
    | HelperFailed => (Raised worker_error,emit w Helper)
    | _ => (Returned large_value,emit w Helper)
    end
  else if magnitude lit =? 37 then (Returned 37,emit w Built) else oom.

Definition chosen lit := if uses_helper true lit then provisional else thirty_seven.

Definition integers_in_text : long_model scene nat nat := {|
  LongConversion.integers := integers;
  layout_info := DigitInfo 30 4 4300 640;
  info_view := λ _ _, None;
  make_info := λ _ _ _, False;
  maximum_digits := λ _, 0;
  has_helper := true;
  trusted_helper := λ _, False;
  compute_digits := λ lit w out after, (out,after) = computed lit w;
  publish := λ lit _, succeed (chosen lit);
  fail := λ _ w e after, e = syntax_error ∧ after = emit w BadLiteral;
  LongConversion.release := λ x err w after, after = emit w (Dropped x err)
|}.

Definition complaint (item : diagnostic nat) err w :=
  emit w (Invalid (match item with InvalidBytes data => data | InvalidText _ => [] end) err).
Definition checked := InputModel integers_in_text
  (λ item err w e after, e = value_error ∧ after = complaint item err w).
Definition model := BufferInput checked interface byte_model image
  (λ _ _ w e after, e = BufferScene.type_error ∧ after = emit w Refusal).

Definition conversion := from_export model.

Definition read_reply data w : answer * scene :=
  let bad written := ((Raised syntax_error,written),emit w BadLiteral) in
  match parse 10 data with
  | LongLiteral.BadBase => bad None
  | LongLiteral.BadLiteral pos => bad (Some pos)
  | Parsed lit =>
      let '(r,mid) := computed lit w in
      match r with
      | Raised e => ((Raised e,None),mid)
      | Returned _ => ((Returned (chosen lit),Some (length data)),mid)
      end
  end.

Lemma base_ten data lit :
  parse 10 data = Parsed lit -> reject_nonzero lit = false.
Proof.
  unfold parse. destruct (split_sign _) as [neg body].
  destruct (validate _ _); last done. by intros [= <-].
Qed.

Lemma computed_success lit w n mid :
  computed lit w = (Returned n,mid) ->
  (faithful integers_in_text w lit -> n = magnitude lit) /\
    (forall out after, LongConversion.finish integers_in_text w lit n mid out after <->
      out = Returned (chosen lit) /\ after = mid).
Proof.
  rewrite /computed /LongConversion.finish /faithful /integers_in_text /= /chosen /succeed /signed. destruct (negative lit); first done.
  destruct (uses_helper true lit) eqn:Hh.
  - intros Hb. have -> : n = large_value by destruct (policy w); inversion Hb.
    split; first by intros [Hbad|Hbad].
    intros out after. split; first by intros [H _].
    intros [-> ->]. split; first done.
    exists large_value. repeat split; try done; by intros [Hbad|Hbad].
  - destruct (Z.eqb_spec (magnitude lit) 37) as [Hm|Hm]; last done.
    intros [= <- <-]. split; first done.
    intros out after. split; first by intros [H _].
    intros [-> ->]. split; first done. exists 37. done.
Qed.

Theorem read_known data w out written after :
  from_string integers_in_text data 10 w out after written <->
    (out,written) = (read_reply data w).1 /\ after = (read_reply data w).2.
Proof.
  unfold from_string, read_reply. destruct (parse 10 data) as [|pos|lit] eqn:Hparse.
  - split.
    + by intros (-> & e & -> & -> & ->).
    + intros [[= -> ->] ->]. split; first done. by exists syntax_error.
  - split.
    + by intros (-> & e & -> & -> & ->).
    + intros [[= -> ->] ->]. split; first done. by exists syntax_error.
  - have Hlimit : limited integers_in_text w lit = false by apply limit_disabled.
    have Hreject := base_ten data lit Hparse.
    rewrite Hlimit. destruct (computed lit w) as [[n|e] mid] eqn:Hc.
    + destruct (computed_success _ _ _ _ Hc) as [Hvalue Hfinish]. split.
      * intros (built & first & Hb & Hp).
        change ((built,first) = computed lit w) in Hb. rewrite Hc in Hb.
        injection Hb as -> ->. destruct Hp as [-> [_ Hf]].
        rewrite /rejects Hreject in Hf. apply Hfinish in Hf as [-> ->]. done.
      * intros [[= -> ->] ->]. exists (Returned n),mid. split; first done.
        split; first done. split; first done. rewrite /rejects Hreject.
        apply Hfinish. done.
    + split.
      * intros (built & first & Hb & Hp).
        change ((built,first) = computed lit w) in Hb. rewrite Hc in Hb.
        injection Hb as -> ->. by destruct Hp as (-> & -> & ->).
      * intros [[= -> ->] ->]. exists (Raised e),mid. done.
Qed.

Definition outcome w (r : result) after :=
  graph_edit (heap w) (heap after) /\ table after = table w /\
    match r with Returned x | Raised x => x ∈ constants end.

Lemma duplicate_resources data w :
  outcome w (duplicate data w).1 (duplicate data w).2.
Proof.
  unfold duplicate. destruct (_ && _); split; try apply SameGraph.
  all: split; first done.
  - cbn [fst]. unfold saved_id. destruct (mutated w); unfold constants; set_solver.
  - cbn [fst]. unfold constants. set_solver.
Qed.

Lemma read_resources data w :
  outcome w (read_reply data w).1.1 (read_reply data w).2.
Proof.
  unfold read_reply. destruct (parse 10 data) as [|pos|lit].
  - split; first apply SameGraph. split; first done. cbn [fst]. unfold constants. set_solver.
  - split; first apply SameGraph. split; first done. cbn [fst]. unfold constants. set_solver.
  - unfold computed, chosen.
    have Hfail : outcome w (Raised allocation_error) (emit w AllocationFailed).
    { split; first apply SameGraph. split; first done. unfold constants. set_solver. }
    destruct (negative lit); first done. destruct (uses_helper true lit).
    + have Hsub : outcome w (Returned provisional) (emit w Helper).
      { split; first apply SameGraph. split; first done. unfold constants. set_solver. }
      have Herror : outcome w (Raised worker_error) (emit w Helper).
      { split; first apply SameGraph. split; first done. unfold constants. set_solver. }
      by destruct (policy w).
    + destruct (magnitude lit =? 37); last done.
      split; first apply SameGraph. split; first done. cbn [fst]. unfold constants. set_solver.
Qed.
