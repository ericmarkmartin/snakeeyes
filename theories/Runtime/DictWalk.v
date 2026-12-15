From Stdlib Require Import List ZArith Lia.
From SnakeEyes.Runtime Require Import Result Protocol Collections.
Import ListNotations.
Local Open Scope Z_scope.

(* Physical positions are binding-specific. A split dictionary can expose
   a dense list in insertion order. A combined table can retain holes
   where entries have been deleted. Only the live projection is public. *)
Definition cells (O : Type) := list (option (O * O)).

Section Cursor.
  Context {O : Type}.

  Fixpoint live_entries (xs : cells O) : list (O * O) :=
    match xs with
    | [] => []
    | None :: rest => live_entries rest
    | Some kv :: rest => kv :: live_entries rest
    end.

  Fixpoint scan (xs : cells O) (i : Z) : option (Z * (O * O)) :=
    match xs with
    | [] => None
    | None :: rest => scan rest (i+1)
    | Some kv :: _ => Some (i+1, kv)
    end.

  Definition remaining (xs : cells O) (pos : Z) :=
    live_entries (skipn (Z.to_nat pos) xs).

  Definition dict_next (xs : cells O) (pos : Z) :=
    if pos <? 0 then None else scan (skipn (Z.to_nat pos) xs) pos.

  Lemma live_length (xs : cells O) :
    (length (live_entries xs) <= length xs)%nat.
  Proof. induction xs as [|[p|] rest IH]; simpl; lia. Qed.

  Local Lemma following xs pos cell tail :
    0 <= pos -> skipn (Z.to_nat pos) xs = (cell : option (O * O)) :: tail ->
    skipn (Z.to_nat (pos+1)) xs = tail.
  Proof.
    intros Hpos Htail. replace (Z.to_nat (pos+1)) with (S (Z.to_nat pos)) by lia.
    revert xs Htail. generalize (Z.to_nat pos). induction n as [|n IH].
    - intros xs H. cbn in H. now subst xs.
    - intros [|x xs] H; [discriminate|]. simpl in H. exact (IH _ H).
  Qed.

  (* A successful call removes exactly one live pair from the remaining
     projection. The position advances by at least one, possibly more. *)
  Lemma next_progress (xs : cells O) pos :
    0 <= pos ->
    match dict_next xs pos with
    | Some (j, kv) => pos < j <= Z.of_nat (length xs) /\
        remaining xs pos = kv :: remaining xs j
    | None => remaining xs pos = []
    end.
  Proof.
    intros Hpos. unfold remaining, dict_next.
    assert (Hok : (pos <? 0) = false) by (apply Z.ltb_ge; lia). rewrite Hok. clear Hok.
    remember (skipn (Z.to_nat pos) xs) as tail eqn:Htail. symmetry in Htail.
    revert pos Hpos Htail. induction tail as [|[p|] rest IH]; intros pos Hpos Htail.
    - reflexivity.
    - simpl. rewrite (following _ _ _ _ Hpos Htail). split; [|reflexivity].
      apply (f_equal (@length _)) in Htail. rewrite length_skipn in Htail. simpl in Htail. lia.
    - simpl. specialize (IH (pos+1) ltac:(lia) (following _ _ _ _ Hpos Htail)).
      destruct (scan rest (pos+1)) as [[j kv]|]; [|assumption].
      destruct IH as [Hj Hrest]. split; [lia|assumption].
  Qed.

  Lemma next_first (xs : cells O) j kv :
    dict_next xs 0 = Some (j, kv) ->
    live_entries xs = kv :: remaining xs j.
  Proof. intro H. pose proof (next_progress xs 0 ltac:(lia)) as Hs. rewrite H in Hs. exact (proj2 Hs). Qed.
End Cursor.

Record walk_model (W O E : Type) := {
  collections : collection_model W O E;
  positions : W -> O -> option (cells O);
  positions_agree : forall w d xs, positions w d = Some xs ->
    entries collections w d = Some (live_entries xs);
  is_string : W -> O -> bool;
  keyword_error : O -> W -> E -> W -> Prop;
  capabilities : W -> O -> capability -> bool;
  list_or_tuple : W -> O -> bool;
  proxy_target : W -> O -> option O;
  proxy_alloc : O -> W -> api_result O E -> W -> Prop;
  proxy_error : O -> W -> E -> W -> Prop
}.
Arguments collections {W O E} _.
Arguments positions {W O E} _.
Arguments positions_agree {W O E} _.
Arguments is_string {W O E} _.
Arguments keyword_error {W O E} _.
Arguments capabilities {W O E} _.
Arguments list_or_tuple {W O E} _.
Arguments proxy_target {W O E} _.
Arguments proxy_alloc {W O E} _.
Arguments proxy_error {W O E} _.

Section Dictionary.
  Context {W O E : Type}.
  Variable model : walk_model W O E.

  Definition valid_keywords w d :=
    match positions model w d with
    | None => false
    | Some xs => forallb (fun kv => is_string model w (fst kv)) (live_entries xs)
    end.

  Definition validate_keywords d w (out : api_result unit E) after :=
    if valid_keywords w d then out = Returned tt /\ after = w
    else exists e, out = Raised e /\ keyword_error model d w e after.

  Lemma keyword_success d w after :
    validate_keywords d w (Returned tt) after ->
    after = w /\ exists pairs, entries (collections model) w d = Some pairs /\
      forall k v, In (k,v) pairs -> is_string model w k = true.
  Proof.
    unfold validate_keywords, valid_keywords.
    destruct (positions model w d) as [xs|] eqn:Hd; [|intros [e [H _]]; discriminate].
    destruct (forallb _ _) eqn:Hkeys; [|intros [e [H _]]; discriminate].
    intros [_ H]. split; [assumption|].
    exists (live_entries xs). split; [exact (positions_agree _ _ _ _ Hd)|].
    intros k v Hin. apply forallb_forall with (x:=(k,v)) in Hkeys; assumption.
  Qed.

  (* A proxy holds the mapping itself. Mutations are visible through it. *)
  Definition make_proxy target w (out : api_result O E) after :=
    if (supports CheckMapping (capabilities model w target) &&
        negb (list_or_tuple model w target))%bool
    then proxy_alloc model target w out after /\
         match out with
         | Returned proxy => proxy_target model after proxy = Some target
         | Raised _ => True
         end
    else exists e, out = Raised e /\ proxy_error model target w e after.
End Dictionary.
