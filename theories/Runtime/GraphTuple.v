From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Length ContainerSize Indexed
  SequenceIndex SequenceStorage TupleView.
Local Open Scope Z_scope.

(* A complete realization of the tuple read fragment. The graph can
   also contain lists and arbitrary subclasses. This view gives no rules
   for a list API, or for mutation of any payload. *)
Section Direct.
  Context `{Countable Id}.
  Variable exc : Id.
  Implicit Types (h : object_heap Id) (xs : list Id) (x : Id) (n : Z).

  Definition tuple_arrays : array_model (object_heap Id) Id Id :=
    {| contents := λ family, match family with
         | TuplePayload => read_tuple | ListPayload => λ _ _, None end;
       index_failure := λ reason h e after, reason = OutOfBounds ∧ e = exc ∧ after = h;
       release_item := λ _ _ _, False;
       commit_list := λ _ _ _ _, False |}.

  (* Outer None excludes malformed or non-tuple receivers. Inner None
     is an ordinary out-of-bounds result for a valid payload. *)
  Definition tuple_probe h (arg : Id * Z) :=
    (λ xs, at_index xs arg.2) <$> read_tuple h arg.1.

  Definition tuple_answer (item : option Id) : api_result Id Id :=
    match item with Some y => Returned y | None => Raised exc end.

  Lemma tuple_probe_at h x xs n :
    read_tuple h x = Some xs -> tuple_probe h (x,n) = Some (at_index xs n).
  Proof. intros Hxs. by rewrite /tuple_probe /= Hxs. Qed.

  Lemma tuple_hit_live h x xs n y :
    heap_closed h -> read_tuple h x = Some xs -> at_index xs n = Some y -> live h y.
  Proof.
    intros Hclosed Hxs Hy. apply read_tuple_exact in Hxs as (d & Hd & Hkind).
    apply (proj1 (Hclosed _ _ Hd)). right; right; right.
    rewrite Hkind. by eapply index_member.
  Qed.

  Lemma tuple_read_exact h xs n out after :
    array_read tuple_arrays xs h n out after <->
    out = tuple_answer (at_index xs n) ∧ after = h.
  Proof.
    split.
    - intros Hread. destruct Hread as [y Hy|e after Hy (_ & -> & ->)]; by rewrite Hy.
    - intros [-> ->]. destruct (at_index xs n) as [y|] eqn:Hy.
      + by apply ReadHit.
      + by apply ReadMiss.
  Qed.
End Direct.

Section Sizes.
  Context `{Countable Id}.
  Variable m : Z.
  Implicit Types (h : object_heap Id) (xs : list Id) (x : Id).

  Definition checked_count xs : option (length_value m) :=
    match decide (0 <= Z.of_nat (length xs) <= m) with
    | left Hbound => Some (make_length _ Hbound)
    | right _ => None
    end.

  Definition tuple_count h x := read_tuple h x ≫= checked_count.

  Definition tuple_sizes : container_view (object_heap Id) Id m :=
    λ family, match family with
      | ContainerSize.TupleItems => tuple_count
      | _ => λ _ _, None
      end.

  Lemma tuple_count_complete h x xs :
    read_tuple h x = Some xs -> Z.of_nat (length xs) <= m ->
    ∃ k, tuple_count h x = Some k ∧ length_Z k = Z.of_nat (length xs).
  Proof.
    intros Hxs Hbound. rewrite /tuple_count Hxs /= /checked_count.
    destruct (decide _); last lia. by eexists.
  Qed.

  Lemma tuple_count_exact h x xs k :
    read_tuple h x = Some xs -> tuple_count h x = Some k ->
    length_Z k = Z.of_nat (length xs).
  Proof.
    intros Hxs. rewrite /tuple_count Hxs /= /checked_count.
    destruct (decide _); last discriminate. by intros [= <-].
  Qed.

  Definition tuple_measure (_ : unit) x h (out : api_result (length_value m) Id) after :=
    ∃ k, tuple_count h x = Some k ∧ out = Returned k ∧ after = h.

  Lemma tuple_measure_exact h x k out after :
    tuple_count h x = Some k -> tuple_measure tt x h out after ->
    out = Returned k ∧ after = h.
  Proof. intros Hk (r & Hr & -> & ->). by simplify_eq. Qed.
End Sizes.

(* Sequence and object protocols additionally require the effective
   built-in slots. Here one class is certified to have those slots.
   Direct reads above remain available for every complete payload. *)
Section Protocol.
  Context `{Countable Id}.
  Variable m : Z.
  Variable cls exc : Id.
  Implicit Types (h : object_heap Id) (xs : list Id) (x : Id) (n : Z).

  Definition builtin_class (_ : object_heap Id) x :=
    if bool_decide (x = cls) then Some tt else None.

  Definition builtin_tuple h x :=
    match h !! x with
    | Some (Some d) => bool_decide (class_id d = cls)
    | _ => false
    end.

  Definition exact_tuple h x xs :=
    read_tuple h x = Some xs ∧ builtin_tuple h x = true ∧ Z.of_nat (length xs) <= m.

  Lemma exact_tuple_record h x d xs :
    object_at h x d -> kind d = Objects.TupleItems xs -> class_id d = cls ->
    Z.of_nat (length xs) <= m -> exact_tuple h x xs.
  Proof.
    intros Hd Hkind Hcls Hlen. split.
    - apply read_tuple_exact. by exists d.
    - by rewrite /builtin_tuple Hd Hcls bool_decide_eq_true_2.
  Qed.

  Definition tuple_sequence : sequence_model (object_heap Id) Id Id m :=
    {| seq_length := tuple_measure m tt;
       has_seq_length := builtin_tuple;
       has_action := λ op, match op with Fetch => builtin_tuple | _ => λ _ _, false end;
       missing_action := λ _ _ _ _ _, False;
       read_item := λ x n h out after, ∃ xs,
         read_tuple h x = Some xs ∧ array_read (tuple_arrays exc) xs h n out after;
       write_item := λ _ _ _ _ _ _, False |}.

  Definition tuple_index xs n := if n <? 0 then n + Z.of_nat (length xs) else n.

  (* Nonnegative indices bypass the length computation. Negative
     indices consult it once, including when the result stays negative. *)
  Definition prepare_tuple h (arg : Id * Z) :=
    if arg.2 <? 0 then (λ k, (arg.1, arg.2 + length_Z k)) <$> tuple_count m h arg.1
    else Some arg.

  Lemma prepare_exact h x xs n :
    exact_tuple h x xs -> prepare_tuple h (x,n) = Some (x,tuple_index xs n).
  Proof.
    intros (Hxs & _ & Hlen). destruct (tuple_count_complete m h x xs Hxs Hlen) as (k & Hk & Hsize).
    by rewrite /prepare_tuple /tuple_index /= Hk /= Hsize; destruct (n <? 0).
  Qed.

  Lemma tuple_adjust h x xs n :
    exact_tuple h x xs ->
    adjust (seq_length tuple_sequence) (has_seq_length tuple_sequence) x h n
      (Returned (tuple_index xs n)) h.
  Proof.
    intros (Hxs & Hslot & Hlen). rewrite /tuple_index. destruct (n <? 0) eqn:Hn.
    - destruct (tuple_count_complete m h x xs Hxs Hlen) as (k & Hk & Hsize).
      rewrite -Hsize. apply Adjusted; [by apply Z.ltb_lt|done|]. by exists k.
    - apply Unadjusted. left. by apply Z.ltb_ge.
  Qed.

  Lemma tuple_adjust_known h x xs n :
    exact_tuple h x xs ->
    known_adjustment tuple_sequence x h n (Returned (tuple_index xs n)) h.
  Proof.
    intros (Hxs & Hslot & Hlen). rewrite /tuple_index. destruct (n <? 0) eqn:Hn.
    - destruct (tuple_count_complete m h x xs Hxs Hlen) as (k & Hk & Hsize).
      rewrite -Hsize. apply (known_length _ _ _ _ (Returned k)); [by apply Z.ltb_lt|done|].
      intros out after. by apply tuple_measure_exact.
    - apply direct. left. by apply Z.ltb_ge.
  Qed.

  Lemma tuple_sequence_read h x xs n out after :
    exact_tuple h x xs ->
    (sequence_read tuple_sequence x h n out after <->
     array_read (tuple_arrays exc) xs h (tuple_index xs n) out after).
  Proof.
    intros Hexact. destruct Hexact as (Hxs & Hslot & Hlen). split.
    - intros Hseq.
      destruct (known_index tuple_sequence x h n (read_item tuple_sequence) Fetch
        (Returned (tuple_index xs n)) h out after Hslot
        (tuple_adjust_known h x xs n (conj Hxs (conj Hslot Hlen))) Hseq)
        as (ys & Hy & Hread). by simplify_eq.
    - intros Hread. apply (ItemSlot _ _ _ _ _ _ _ _ _ (tuple_index xs n) h); first done.
      + by apply tuple_adjust.
      + by exists xs.
  Qed.

  Lemma tuple_sequence_exact h x xs n out after :
    exact_tuple h x xs ->
    (sequence_read tuple_sequence x h n out after <->
      out = tuple_answer exc (at_index xs (tuple_index xs n)) ∧ after = h).
  Proof. intros Hx. by rewrite (tuple_sequence_read h x xs n out after Hx) tuple_read_exact. Qed.
End Protocol.
