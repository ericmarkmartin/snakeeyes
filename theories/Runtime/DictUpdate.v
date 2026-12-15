From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list decidable.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Number Mutation HashProbe.

(* Writes into an unwatched combined dictionary. The empty-keys
   shortcut is tested after hashing. A regular insertion can allocate
   or convert a table even when it started in a different layout. *)
Record update_model (W O P E : Type) (maximum : Z) := {
  probes : probe_protocol W O P E maximum;
  writable : W -> O -> Prop;
  retain_pair : O -> O -> W -> W -> Prop;
  empty_keys : W -> O -> bool;
  add_entry : O -> O -> O -> hash_value maximum -> effect W unit E;
  change_entry : O -> O -> O -> option O -> W -> W -> Prop;
  missing_key : O -> W -> E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments probes {W O P E maximum} _.
Arguments writable {W O P E maximum} _.
Arguments retain_pair {W O P E maximum} _.
Arguments empty_keys {W O P E maximum} _.
Arguments add_entry {W O P E maximum} _.
Arguments change_entry {W O P E maximum} _.
Arguments missing_key {W O P E maximum} _.
Arguments release {W O P E maximum} _.

(* An exception raised by __hash__ follows a different cleanup path
   from one raised by a comparison, even if it is the same exception. *)
Inductive destination (O E : Type) (maximum : Z) :=
| HashFailed (err : E)
| EmptyKeys (h : hash_value maximum)
| Probed (h : hash_value maximum) (answer : api_result (option (O * O)) E).
Arguments HashFailed {O E maximum} _.
Arguments EmptyKeys {O E maximum} _.
Arguments Probed {O E maximum} _ _.

Definition search_error {O E maximum} (d : destination O E maximum) :=
  match d with
  | HashFailed err => Some err
  | EmptyKeys _ => None
  | Probed _ answer => pending answer
  end.

Section Update.
  Context {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : update_model W O P E maximum.
  Variable x key : O.
  Variable value : option O.
  Local Notation hash := (compute_hash (probes m) key).
  Local Notation find := (known_hash (probes m) Dictionary x key).
  Local Notation table w := (contents (probes m) Dictionary w x).
  Local Notation dest := (destination O E maximum).
  Implicit Types (d : dest) (out : api_result unit E).

  Definition prepare (w after : W) :=
    match value with
    | Some v => retain_pair m key v w after
    | None => after = w
    end.

  Definition shortcut w :=
    match value with Some _ => empty_keys m w x | None => false end.

  Definition search w d mid :=
    match d with
    | HashFailed e => hash w (Raised e) mid
    | EmptyKeys h => hash w (Returned h) mid /\ shortcut mid = true
    | Probed h result => exists ready, hash w (Returned h) ready /\
        shortcut ready = false /\ find h ready result mid
    end.

  (* Identity replacement leaves the table and its version unchanged.
     The old value still supplies the reference consumed at release. *)
  Definition change resident old w after :=
    if bool_decide (value = Some old) then after = w
    else change_entry m x resident old value w after.

  Definition miss h : effect W unit E :=
    match value with
    | Some v => add_entry m x key v h
    | None => reject (missing_key m key)
    end.

  Definition commit d : effect W unit E :=
    match d with
    | HashFailed e | Probed _ (Raised e) => λ w out after, out = Raised e /\ after = w
    | EmptyKeys h | Probed h (Returned None) => miss h
    | Probed _ (Returned (Some (resident,old))) => λ w out after,
        out = Returned tt /\ change resident old w after
    end.

  (* This list describes individual reference occurrences. A successful
     replacement consumes the incoming value, keeps the resident key,
     and releases the displaced value before the caller's extra key.
     Deletion clears the row before releasing either detached edge. *)
  Definition releases d out : list O :=
    match value,d,out with
    | Some v,HashFailed _,_ | Some v,EmptyKeys _,Raised _ => [key;v]
    | Some v,Probed _ _,Raised _ => [v;key]
    | Some _,Probed _ (Returned (Some (_,old))),Returned _ => [old;key]
    | None,Probed _ (Returned (Some (resident,old))),Returned _ => [resident;old]
    | _,_,_ => []
    end.

  Definition write : effect W unit E := λ w out after,
    exists ready d mid installed, prepare w ready /\ search ready d mid /\
      commit d mid out installed /\
      release_all (release m) (releases d out) (pending out) installed after.

  Lemma search_hit w h resident old mid :
    search w (Probed h (Returned (Some (resident,old)))) mid ->
    active_pair (table mid) (resident,old).
  Proof.
    intros (ready & _ & _ & Hfound).
    exact (probe_active (probes m) Dictionary x key h _ _ _ _ Hfound).
  Qed.

  Lemma search_miss w h mid :
    search w (Probed h (Returned None)) mid ->
    table_lookup (probes m) Dictionary x key w (Returned None) mid.
  Proof.
    intros (ready & Hhash & _ & Hfound).
    by exists (Returned h), ready.
  Qed.

  Lemma error_unchanged d mid e out after :
    search_error d = Some e -> commit d mid out after ->
    out = Raised e /\ after = mid.
  Proof.
    destruct d as [err|h|h [[pair|]|err]]; try discriminate;
      intros [= <-]; done.
  Qed.

  Lemma no_resize_on_hit h resident old mid out after :
    value = Some old ->
    commit (Probed h (Returned (Some (resident,old)))) mid out after ->
    out = Returned tt /\ after = mid.
  Proof.
    intros Hv. rewrite /commit /change. case_bool_decide; [done|contradiction].
  Qed.
End Update.

Section Interface.
  Context {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : update_model W O P E maximum.
  Variable base : write_model W O E.

  Definition dictionary_writes : write_model W O E := {|
    is_unicode := is_unicode base;
    is_dictionary := writable m;
    write_slots := write_slots base;
    write_effect := λ route,
      match route with
      | DictStorage => write m
      | _ => write_effect base route
      end
  |}.

  Lemma dict_write_exact x key value w out after :
    write_call dictionary_writes DictWrite x key value w out after <->
    write m x key value w out after.
  Proof.
    split; first by intros [Hwrite _].
    intros Hwrite. split; first done. destruct out; [discriminate|done].
  Qed.

  Lemma other_write kind x key value w out after :
    kind ≠ DictWrite ->
    write_call dictionary_writes kind x key value w out after <->
    write_call base kind x key value w out after.
  Proof.
    intros Hkind. destruct kind; last contradiction.
    - rewrite /write_call /select_write /=.
      by destruct (write_slots base w x SetAttribute).
    - rewrite /write_call /select_write /=.
      by destruct (write_slots base w x AssignSubscript), (write_slots base w x AssignIndex).
  Qed.
End Interface.


Section Traces.
  Context {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : update_model W O P E maximum.
  Variable x key : O.
  Variable value : option O.
  Local Notation hash := (compute_hash (probes m) key).
  Local Notation lookup := (table_lookup (probes m) Dictionary x key).
  Local Notation visit := (search m x key value).
  Local Notation dest := (destination O E maximum).

  Definition search_at w (d : dest) mid :=
    forall choice reached, visit w choice reached <-> choice = d /\ reached = mid.

  Lemma hash_failed_at w e mid :
    effect_at hash w (Raised e) mid -> search_at w (HashFailed e) mid.
  Proof.
    intros Hhash [err|h|h result] reached; rewrite /search.
    - rewrite Hhash. split; intros [He ->]; by injection He as ->.
    - rewrite Hhash. split; [intros [[He _] _]|intros [He _]]; discriminate.
    - split; last by intros [He _]; discriminate.
      intros (ready & Hreturn & _). apply Hhash in Hreturn as [He _]. discriminate.
  Qed.

  Lemma empty_keys_at w h mid :
    effect_at hash w (Returned h) mid -> shortcut m x value mid = true ->
    search_at w (EmptyKeys h) mid.
  Proof.
    intros Hhash Hempty [err|k|k result] reached; rewrite /search.
    - rewrite Hhash. split; intros [He _]; discriminate.
    - rewrite Hhash. split.
      + intros [[[= ->] ->] _]. done.
      + intros [[= ->] ->]. done.
    - split; last by intros [He _]; discriminate.
      intros (ready & Hreturn & Hfull & _). apply Hhash in Hreturn as [_ ->]. congruence.
  Qed.

  Lemma probed_at w h ready result mid :
    effect_at hash w (Returned h) ready -> shortcut m x value ready = false ->
    effect_at lookup w result mid -> search_at w (Probed h result) mid.
  Proof.
    intros Hhash Hfull Hlookup [err|k|k answer] reached; rewrite /search.
    - rewrite Hhash. split; intros [He _]; discriminate.
    - rewrite Hhash. split; last by intros [He _]; discriminate.
      intros [[_ ->] Hempty]. congruence.
    - split.
      + intros (start & Hreturn & Hnormal & Hprobe).
        apply Hhash in Hreturn as [[= ->] ->].
        have Hrun : lookup w answer reached.
        { exists (Returned h), ready. split; last done. by apply Hhash. }
        by apply Hlookup in Hrun as [-> ->].
      + intros [[= -> ->] ->]. exists ready. split; first by apply Hhash.
        split; first done. apply (chain_at _ _ _ _ _ Hhash). by apply Hlookup.
  Qed.

  Lemma write_at w ready d mid answer installed last :
    (forall after, prepare m key value w after <-> after = ready) ->
    search_at ready d mid ->
    effect_at (commit m x key value d) mid answer installed ->
    (forall after, release_all (release m) (releases key value d answer)
      (pending answer) installed after <-> after = last) ->
    effect_at (write m x key value) w answer last.
  Proof.
    intros Hprep Hsearch Hcommit Hrelease out after. split.
    - intros (start & choice & found & done & Hstart & Hvisit & Hstore & Hdrop).
      apply Hprep in Hstart as ->. apply Hsearch in Hvisit as [-> ->].
      apply Hcommit in Hstore as [-> ->]. split; first done. by apply Hrelease.
    - intros [-> ->]. exists ready,d,mid,installed. split; first by apply Hprep.
      split; first by apply Hsearch. split; [by apply Hcommit|by apply Hrelease].
  Qed.
End Traces.
