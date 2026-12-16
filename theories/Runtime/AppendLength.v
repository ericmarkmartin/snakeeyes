From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram
  Length ContainerSize Indexed IndexDispatch SequenceStorage GraphTuple HintExample GraphCollection
  GraphCollectionAPI GraphIndex GraphList GraphListEdit GraphSlot GraphSigned SignedScript GraphSize.
Local Open Scope Z_scope.

(* The sequence length method calls PyList_Append(self, self) and
   returns a constant if it succeeds. The inherited mapping method
   reads the stored count. Neither method needs a new external root. *)
Section Methods.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable m : Z.
  Variable reported : length_value m.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation reserve := (missing profile).
  Local Notation base := (SignedScript.callbacks cfg reserve m).
  Implicit Types (w after : state) (x : Id) (h : sequence_header Id)
    (xs : list Id) (protocol : length_protocol) (i : Z) (v : option Id).
  Local Notation admitted w x xs := (admit_size profile w x (S (length xs))).
  Local Notation grown w x h xs := (edit w x h (xs ++ [x])).

  Definition append x : program state unit Id := λ w,
    match target w x with
    | Some (h,xs) => GraphListEdit.execute cfg profile w x h xs (Insert None x)
    | None => (Raised (report cfg TypeFault),w)
    end.

  Lemma append_at w x h xs :
    row w x h xs -> append x w =
      if admitted w x xs then (Returned tt,grown w x h xs) else (Raised (memory cfg),w).
  Proof.
    intros Hrow. rewrite /append (proj2 (target_exact _ _ _ _) Hrow). apply append_result.
  Qed.

  Definition respond {A} (value : A) x := chain (related (append x)) (λ _, succeed value).

  Lemma response_at {A} (value : A) w x h xs :
    row w x h xs ->
    effect_at (respond value x) w
      (if admitted w x xs then Returned value else Raised (memory cfg))
      (if admitted w x xs then grown w x h xs else w).
  Proof.
    intros Hrow. have Ha := related_ok (append x) w.
    rewrite (append_at _ _ _ _ Hrow) in Ha. unfold respond. destruct (admitted w x xs).
    - exact (chain_success_at _ _ tt w _ _ _ Ha (λ _ _, iff_refl _)).
    - exact (chain_error_at _ _ (memory cfg) w w Ha).
  Qed.

  Definition method x := respond reported x.

  Lemma method_at w x h xs :
    row w x h xs ->
    effect_at (method x) w
      (if admitted w x xs then Returned reported else Raised (memory cfg))
      (if admitted w x xs then grown w x h xs else w).
  Proof. apply response_at. Qed.

  Definition callbacks : sequence_model state Id Id m := {|
    has_seq_length := has_seq_length base;
    seq_length := method;
    has_action := has_action base;
    missing_action := missing_action base;
    read_item := read_item base;
    write_item := write_item base
  |}.

  Definition mapping x : effect state (length_value m) Id := λ w out after,
    exists xs, contents table ListPayload w x = Some xs /\
      out = measured cfg m xs /\ after = w.

  Definition size := GraphSize.size cfg m callbacks SignedScript.available mapping.
  Definition signed := GraphSigned.model cfg reserve m callbacks.

  Lemma selection w x h xs :
    subclass cfg w x h xs ->
    GraphSize.lookup cfg m callbacks SignedScript.available ObjectSize w x = Some SequenceMethod /\
    GraphSize.lookup cfg m callbacks SignedScript.available SequenceSize w x = Some SequenceMethod /\
    GraphSize.lookup cfg m callbacks SignedScript.available MappingSize w x = Some MappingMethod.
  Proof.
    intros Hsub. have Hkind := proj2 (unrecognized cfg w x h xs Hsub).
    have Htarget := proj2 (target_exact _ _ _ _) (proj1 Hsub).
    rewrite /GraphSize.lookup /GraphSize.sequence /GraphSize.mapping Hkind.
    cbn [callbacks SignedScript.callbacks has_seq_length].
    by rewrite /SignedScript.available Htarget.
  Qed.

  Lemma size_at protocol w x h xs :
    subclass cfg w x h xs -> protocol <> MappingSize ->
    effect_at (size protocol x) w
      (if admitted w x xs then Returned reported else Raised (memory cfg))
      (if admitted w x xs then grown w x h xs else w).
  Proof.
    intros Hsub Hproto out last.
    destruct (selection _ _ _ _ Hsub) as (Ho & Hs & _).
    have Hlookup : GraphSize.lookup cfg m callbacks SignedScript.available protocol w x =
        Some SequenceMethod by destruct protocol.
    rewrite /size (selected _ _ _ _ _ _ _ _ _ _ _ Hlookup).
    exact (method_at _ _ _ _ (proj1 Hsub) _ _).
  Qed.

  Lemma mapping_at w x h xs :
    subclass cfg w x h xs -> effect_at (size MappingSize x) w (measured cfg m xs) w.
  Proof.
    intros Hsub out last.
    have Hlookup := proj2 (proj2 (selection _ _ _ _ Hsub)).
    have Hrow := public_contents (operations cfg) _ _ _ _ _ (proj1 Hsub).
    rewrite /size (selected _ _ _ _ _ _ _ _ _ _ _ Hlookup).
    split.
    - intros (ys & Hy & Hout & ->).
      change (contents table ListPayload w x = Some xs) in Hrow.
      rewrite Hrow in Hy. by injection Hy as <-.
    - intros [-> ->]. by exists xs.
  Qed.

  Local Notation call := (sequence_call (seq_length signed) (has_seq_length signed)
    (has_action signed) (missing_action signed)).

  (* A nonnegative index skips the callback. Otherwise add the
     reported count once and choose the item in the resulting row. *)
  Lemma item_at {A : Type} (invoke : Id -> Z -> effect state A Id)
      op w x h xs i out last :
    subclass cfg w x h xs ->
    call invoke op x w i out last <->
      if i <? 0 then
        if admitted w x xs
        then invoke x (i + length_Z reported) (grown w x h xs) out last
        else out = Raised (memory cfg) /\ last = w
      else invoke x i w out last.
  Proof.
    intros Hsub. destruct (unrecognized cfg _ _ _ _ Hsub) as [Hview Hkind].
    have Htarget := proj2 (target_exact _ _ _ _) (proj1 Hsub).
    rewrite (index_exact signed) /dispatch_index /index_path.
    cbn [signed GraphSigned.model has_action has_seq_length].
    rewrite Hkind. cbn [callbacks SignedScript.callbacks has_action has_seq_length].
    rewrite /SignedScript.available Htarget. destruct (i <? 0); last done.
    cbn [andb index_body signed GraphSigned.model seq_length].
    have Hlen : effect_at (seq_length signed x) w
        (if admitted w x xs then Returned reported else Raised (memory cfg))
        (if admitted w x xs then grown w x h xs else w).
    { intros r mid. cbn [signed GraphSigned.model seq_length].
      rewrite Hview. exact (method_at _ _ _ _ (proj1 Hsub) _ _). }
    destruct (admitted w x xs).
    - exact (chain_at _ _ reported _ _ Hlen _ _).
    - exact (chain_error_at _ _ _ _ _ Hlen _ _).
  Qed.

  Lemma read_at w x h xs i :
    subclass cfg w x h xs ->
    effect_at (read_item signed x i) w
      (tuple_answer (index_id reserve) (at_index xs i)) w.
  Proof.
    intros Hsub out last. have Hview := proj1 (unrecognized cfg _ _ _ _ Hsub).
    have Ht := proj2 (target_exact _ _ _ _) (proj1 Hsub).
    cbn [signed GraphSigned.model read_item]. rewrite Hview.
    cbn [callbacks SignedScript.callbacks read_item]. rewrite Ht.
    exact (read_exact cfg reserve _ _ _ _ _).
  Qed.

  Lemma positive_read w x h xs i :
    subclass cfg w x h xs -> 0 <= i ->
    effect_at (λ start, sequence_read signed x start i) w
      (tuple_answer (index_id reserve) (at_index xs i)) w.
  Proof.
    intros Hsub Hi out last.
    rewrite /sequence_read (item_at _ _ _ _ _ _ _ _ _ Hsub) (proj2 (Z.ltb_ge _ _) Hi).
    exact (read_at _ _ _ _ _ Hsub _ _).
  Qed.

  Lemma negative_read w x h xs i :
    subclass cfg w x h xs -> i < 0 -> admitted w x xs = true ->
    effect_at (λ start, sequence_read signed x start i) w
      (tuple_answer (index_id reserve) (at_index (xs ++ [x]) (i + length_Z reported)))
      (grown w x h xs).
  Proof.
    intros Hsub Hi Hgrow out last.
    rewrite /sequence_read (item_at _ _ _ _ _ _ _ _ _ Hsub) (proj2 (Z.ltb_lt _ _) Hi) Hgrow.
    exact (read_at _ _ _ _ _ (subclass_edit cfg w x h xs (xs ++ [x]) Hsub) _ _).
  Qed.

  Lemma negative_write w x h xs i v out last :
    subclass cfg w x h xs -> i < 0 -> admitted w x xs = true ->
    sequence_write signed v x w i out last <->
      update cfg reserve (grown w x h xs) x h (xs ++ [x])
        (i + length_Z reported) v out last.
  Proof.
    intros Hsub Hi Hgrow.
    have Hnew := subclass_edit cfg w x h xs (xs ++ [x]) Hsub.
    have Hview := proj1 (unrecognized cfg _ _ _ _ Hnew).
    have Ht := proj2 (target_exact _ _ _ _) (proj1 Hnew).
    rewrite /sequence_write (item_at _ _ _ _ _ _ _ _ _ Hsub) (proj2 (Z.ltb_lt _ _) Hi) Hgrow.
    cbn [signed GraphSigned.model write_item]. rewrite Hview.
    cbn [callbacks SignedScript.callbacks write_item]. by rewrite Ht.
  Qed.

  Lemma growth_refused {A : Type} (invoke : Id -> Z -> effect state A Id)
      op w x h xs i :
    subclass cfg w x h xs -> i < 0 -> admitted w x xs = false ->
    effect_at (λ start, call invoke op x start i) w (Raised (memory cfg)) w.
  Proof.
    intros Hsub Hi Hfail out last.
    by rewrite (item_at _ _ _ _ _ _ _ _ _ Hsub) (proj2 (Z.ltb_lt _ _) Hi) Hfail.
  Qed.
End Methods.
