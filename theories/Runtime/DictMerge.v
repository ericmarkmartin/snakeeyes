From Stdlib Require Import List Bool ZArith.
From SnakeEyes.Runtime Require Import Result Indexed Collections Lookup Mutation Sequence Iteration.
Import ListNotations.

Inductive merge_source := FromMapping | FromPairs.

(* The optimized dictionary route can reuse stored hashes or clone a
   table. It is selected only for dictionaries using dict_iter. *)
Record merge_model (W O E : Type) := {
  store : collection_model W O E;
  sequences : sequence_ops W O E;
  lookups : lookup_model W O E;
  tables : table_model W O E;
  writes : write_model W O E;
  advance : O -> W -> api_result (option O) E -> W -> Prop;
  is_stop : E -> bool;
  release_stop : E -> W -> W -> Prop;
  (* Drop references in the listed order while preserving the indicator. *)
  release : list O -> option E -> W -> W -> Prop;
  same : forall a b : O, {a = b} + {a <> b};
  dict_iter : W -> O -> bool;
  bulk : bool -> O -> O -> W -> api_result unit E -> W -> Prop;
  set_default : O -> O -> O -> W -> api_result unit E -> W -> Prop;
  conversion_error : nat -> E -> W -> E -> W -> Prop;
  length_error : nat -> nat -> W -> E -> W -> Prop
}.
Arguments store {W O E} _.
Arguments sequences {W O E} _.
Arguments lookups {W O E} _.
Arguments tables {W O E} _.
Arguments writes {W O E} _.
Arguments advance {W O E} _.
Arguments is_stop {W O E} _.
Arguments release_stop {W O E} _.
Arguments release {W O E} _.
Arguments same {W O E} _.
Arguments dict_iter {W O E} _.
Arguments bulk {W O E} _.
Arguments set_default {W O E} _.
Arguments conversion_error {W O E} _.
Arguments length_error {W O E} _.

Section Merge.
  Context {W O E : Type}.
  Variable m : merge_model W O E.
  Variable target src : O.
  Local Notation status := (api_result unit E).
  Local Notation effect := (api_result (option (O * O)) E).

  Definition valid_target w := exists kvs, entries (store m) w target = Some kvs.

  Definition fetch_next := next_call (advance m) (is_stop m) (release_stop m).
  Definition close (it : O) temps (out : status) mid after :=
    match out with
    | Returned _ => release m temps None mid after
    | Raised e => release m (temps ++ [it]) (Some e) mid after
    end.

  Definition written (k v : O) (out : status) : effect :=
    match out with Returned _ => Returned (Some (k,v)) | Raised e => Raised e end.

  (* Suppressing replacements checks membership before invoking
     src[key]. A miss can be followed by a callback that inserts key
     into the target. In that case the final write still replaces it. *)
  Definition need_value (replace : bool) k w (out : api_result bool E) after :=
    if replace then out = Returned true /\ after = w else
    match out with
    | Returned fetch => key_call (tables m) (ContainsKey Dictionary) target k w
                          (Returned (negb fetch)) after
    | Raised e => key_call (tables m) (ContainsKey Dictionary) target k w (Raised e) after
    end.

  Inductive mapping_step (replace : bool) (it k : O) (w : W) : effect -> W -> Prop :=
  | KeepKey mid after :
      need_value replace k w (Returned false) mid ->
      release m [k] None mid after ->
      mapping_step replace it k w (Returned None) after
  | ContainsFailure e mid after :
      need_value replace k w (Raised e) mid ->
      release m [k;it] (Some e) mid after ->
      mapping_step replace it k w (Raised e) after
  | FetchFailure e ready mid after :
      need_value replace k w (Returned true) ready ->
      get (lookups m) Item src k ready (Raised e) mid ->
      release m [it;k] (Some e) mid after ->
      mapping_step replace it k w (Raised e) after
  | StoreValue v ready read out mid after :
      need_value replace k w (Returned true) ready ->
      get (lookups m) Item src k ready (Returned v) read ->
      write_call (writes m) DictWrite target k (Some v) read out mid ->
      close it [k;v] out mid after ->
      mapping_step replace it k w (written k v out) after.

  Lemma skip_existing it k w out after :
    (forall r u, key_call (tables m) (ContainsKey Dictionary) target k w r u -> r = Returned true) ->
    mapping_step false it k w out after ->
    out = Returned None /\ exists mid,
      key_call (tables m) (ContainsKey Dictionary) target k w (Returned true) mid /\
      release m [k] None mid after.
  Proof.
    intros Hfound Hstep. destruct Hstep as [mid a H Hdrop | e mid a H _ |
      e u mid a H _ _ | v u r s mid a H _ _ _]; simpl in H.
    - eauto.
    - specialize (Hfound _ _ H). discriminate.
    - specialize (Hfound _ _ H). discriminate.
    - specialize (Hfound _ _ H). discriminate.
  Qed.

  Definition fast_view w fast_obj items :=
    exists family, exact (sequences m) family w fast_obj = true /\
      contents (arrays (store m)) family w fast_obj = Some items.

  Definition pair_write (replace : bool) k v w out after :=
    if replace then write_call (writes m) DictWrite target k (Some v) w out after
    else set_default m target k v w out after.

  (* Pair conversion uses PySequence_Fast before the arity check. A
     successful conversion owns a second reference, even when fast_obj
     and item are identical. The cleanup order differs on failure. *)
  Inductive pair_step (replace : bool) (it item : O) (i : nat) (w : W) : effect -> W -> Prop :=
  | ConvertFailure e e' mid pending after :
      fast (sequences m) item [] w (Raised e) mid ->
      (if type_error (sequences m) e then conversion_error m i e mid e' pending
       else e' = e /\ pending = mid) ->
      release m [item;it] (Some e') pending after ->
      pair_step replace it item i w (Raised e') after
  | BadLength fast_obj items e mid pending after :
      fast (sequences m) item [] w (Returned fast_obj) mid ->
      fast_view mid fast_obj items -> length items <> 2%nat ->
      length_error m i (length items) mid e pending ->
      release m [item;fast_obj;it] (Some e) pending after ->
      pair_step replace it item i w (Raised e) after
  | StorePair fast_obj k v ready mid out after :
      fast (sequences m) item [] w (Returned fast_obj) ready ->
      fast_view ready fast_obj [k;v] -> pair_write replace k v ready out mid ->
      (match out with
       | Returned _ => release m [k;v;fast_obj;item] None mid after
       | Raised e => release m [k;v;item;fast_obj;it] (Some e) mid after
       end) ->
      pair_step replace it item i w (written k v out) after.

  Definition one_step source replace it item i :=
    match source with
    | FromMapping => mapping_step replace it item
    | FromPairs => pair_step replace it item i
    end.

  (* Record each attempted assignment that completed successfully.
     An absent entry represents a skipped mapping key. The sequence is
     retained even if a subsequent operation fails. *)
  Inductive merge_loop (source : merge_source) (replace : bool) (it : O) :
      nat -> W -> list (option (O * O)) -> status -> W -> Prop :=
  | MergeDone i w mid after :
      fetch_next it w None None mid -> release m [it] None mid after ->
      merge_loop source replace it i w [] (Returned tt) after
  | AdvanceError i w e mid after :
      fetch_next it w None (Some e) mid -> release m [it] (Some e) mid after ->
      merge_loop source replace it i w [] (Raised e) after
  | MergeError i w item e mid after :
      fetch_next it w (Some item) None mid ->
      one_step source replace it item i mid (Raised e) after ->
      merge_loop source replace it i w [] (Raised e) after
  | MergeMore i w item event mid next events out after :
      fetch_next it w (Some item) None mid ->
      one_step source replace it item i mid (Returned event) next ->
      merge_loop source replace it (S i) next events out after ->
      merge_loop source replace it i w (event :: events) out after.

  Definition open_stream source w out after :=
    match source with
    | FromPairs => acquire (sequences m) src w out after
    | FromMapping =>
        exists keys mid, collect_call (store m) (Project Mapping Keys) src w keys mid /\
        match keys with
        | Raised e => out = Raised e /\ after = mid
        | Returned ks => exists ready, acquire (sequences m) ks mid out ready /\
            release m [ks] (match out with Returned _ => None | Raised e => Some e end) ready after
        end
    end.

  Definition streamed source replace w (out : status) after :=
    exists start mid, open_stream source w start mid /\
    match start with
    | Raised e => out = Raised e /\ after = mid
    | Returned it => exists events, merge_loop source replace it 0 mid events out after
    end.

  Definition direct w :=
    match entries (store m) w src with Some _ => dict_iter m w src | None => false end.

  Definition empty w obj :=
    match entries (store m) w obj with Some [] => true | _ => false end.

  Definition merge_call source (replace : bool) w (out : status) after :=
    if match source with FromMapping => direct w | FromPairs => false end then
      if same m target src then out = Returned tt /\ after = w
      else if empty w src then out = Returned tt /\ after = w
      else bulk m (replace || empty w target)%bool target src w out after
    else streamed source replace w out after.

  (* A successful call returns a dictionary usable by a subsequent
     operation even if a callback changed all of its entries. *)
  Definition merge source replace w out after :=
    merge_call source replace w out after /\
    match out with Returned _ => valid_target after | Raised _ => True end.

  Lemma merge_self replace w out after :
    target = src -> direct w = true ->
    merge FromMapping replace w out after -> out = Returned tt /\ after = w.
  Proof.
    intros Heq Hdirect [H _]. unfold merge_call in H. rewrite Hdirect in H.
    destruct (same m target src); [assumption|contradiction].
  Qed.

  Lemma merge_uses_pairs replace w out after :
    merge FromPairs replace w out after -> streamed FromPairs replace w out after.
  Proof. intros [H _]. exact H. Qed.
End Merge.

(* A useful specialization when equality is stable and the callbacks
   cannot mutate the target. The first equal resident key retains its
   identity and position. Only the value changes when replacing. *)
Section Replay.
  Context {W O E : Type}.
  Variable equal : O -> O -> bool.

  Fixpoint put (replace : bool) (k v : O) (xs : list (O * O)) : list (O * O) :=
    match xs with
    | [] => [(k,v)]
    | (key,old) :: rest =>
        if equal key k then (key, if replace then v else old) :: rest
        else (key,old) :: put replace k v rest
    end.

  Definition replay_one (replace : bool) xs (event : option (O * O)) :=
    match event with None => xs | Some (k,v) => put replace k v xs end.

  Lemma keep_resident k v xs :
    (exists key old, In (key,old) xs /\ equal key k = true) ->
    put false k v xs = xs.
  Proof.
    induction xs as [|[a b] xs IH].
    - intros (key & old & H & _). contradiction.
    - intros (key & old & [H|H] & Heq); simpl.
      + inversion H; subst. now rewrite Heq.
      + destruct (equal a k); [reflexivity|]. f_equal. apply IH. eauto.
  Qed.

  Variable m : merge_model W O E.
  Variable target src : O.
  Variable source : merge_source.
  Variable replace : bool.
  Variable it : O.
  Local Definition snapshot (w : W) := entries (store m) w target.

  (* These are local obligations at one next or assignment operation,
     including its cleanup. Arbitrary re-entrant merges need not satisfy
     either condition and still have the general merge_loop relation. *)
  Hypothesis next_stable : forall w item mid,
    fetch_next m it w item None mid -> snapshot mid = snapshot w.
  Hypothesis done_stable : forall w after,
    release m [it] None w after -> snapshot after = snapshot w.
  Hypothesis step_stable : forall item i w event after xs,
    one_step m target src source replace it item i w (Returned event) after ->
    snapshot w = Some xs -> snapshot after = Some (replay_one replace xs event).

  Theorem replay_success i w events after xs :
    merge_loop m target src source replace it i w events (Returned tt) after ->
    snapshot w = Some xs ->
    snapshot after = Some (fold_left (replay_one replace) events xs).
  Proof.
    intros Hrun. remember (Returned tt) as out eqn:Hout in Hrun. revert xs Hout.
    induction Hrun as [i w mid final Hnext Hrelease
      |i w e mid final _ _|i w x e mid final _ _
      |i w item event mid next events result final Hnext Hstep Hrest IH];
      intros xs Hout Hxs; try discriminate.
    - rewrite (done_stable _ _ Hrelease), (next_stable _ _ _ Hnext). exact Hxs.
    - simpl. apply IH; [assumption|]. eapply step_stable; [exact Hstep|].
      now rewrite (next_stable _ _ _ Hnext).
  Qed.
End Replay.

Definition apply_layers {W O E} (m : merge_model W O E) target defaults changes w out after :=
  exists first mid, merge m target defaults FromPairs false w first mid /\
    match first with
    | Returned _ => merge m target changes FromMapping true mid out after
    | Raised e => out = Raised e /\ after = mid
    end.

Lemma defaults_failure {W O E} (m : merge_model W O E) target defaults changes w e failed out after :
  (forall result mid, merge m target defaults FromPairs false w result mid ->
    result = Raised e /\ mid = failed) ->
  apply_layers m target defaults changes w out after ->
  out = Raised e /\ after = failed.
Proof.
  intros Hfail (first & mid & Hmerge & Hnext).
  destruct (Hfail _ _ Hmerge) as [-> ->]. exact Hnext.
Qed.
