From Stdlib Require Import List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects OnError Text Codecs Lookup Names Modules
  ImportCache RelativeNames.
Import ListNotations.
Local Open Scope Z_scope.

Record importer (W O P E : Type) := {
  resolution : resolver W O P E;
  (* Collect the optional sys paths and run the import audit hooks. *)
  audit : O -> effect W unit E;
  find_and_load : O -> effect W O E;
  handle_fromlist : O -> O -> effect W O E
}.
Arguments resolution {W O P E} _.
Arguments audit {W O P E} _.
Arguments find_and_load {W O P E} _.
Arguments handle_fromlist {W O P E} _.

Section Import.
  Context {W O P E : Type}.
  Variable m : importer W O P E.
  Let r := resolution m.
  Let reg := registry r.
  Let ops := module_ops reg.
  Let strings := Codecs.strings (codec_ops ops).
  Local Notation drop := (release_value ops).
  Local Notation drops := (release_all drop).

  Definition load abs :=
    on_error drop abs (chain (audit m abs) (fun _ => find_and_load m abs)).

  (* A recheck miss or replacement takes the same path as an initial
     miss, after disposing of the references from both lookups. *)
  Definition confirm_or_load abs obj :=
    chain (on_error drops [abs; obj]
      (chain (ensure_initialized reg abs obj) (fun _ =>
        chain (find reg abs) (recheck reg obj)))) (fun confirmed =>
      match confirmed with Some x => succeed x | None => load abs end).

  Definition obtain abs :=
    chain (on_error drop abs (find reg abs)) (fun hit =>
      match hit with
      | None => load abs
      | Some x =>
          match same reg x (none_value ops) with
          | left _ => chain (discard reg x) (fun _ => load abs)
          | right _ => confirm_or_load abs x
          end
      end).

  (* The absolute-name reference and the module reference survive until
     selection has finished. CPython releases them in this order. *)
  Definition select abs (choose : O -> effect W O E) :=
    chain (obtain abs) (fun obj => cleanup drops [abs; obj] (choose obj)).

  Definition trimmed (action : effect W O E) : effect W O E := fun w out after =>
    exists mid, action w out mid /\
      match out with Returned _ => after = mid | Raised e => trim reg e mid after end.

  Definition absolute obj (s : text) : effect W O E :=
    match s with
    | [] => reject (failure r EmptyName)
    | _ => succeed obj
    end.

  (* A dotted absolute name recurses only on the substring before its
     first dot. The first_prefix lemma excludes any further recursion. *)
  Definition top obj prefix :=
    trimmed (chain (absolute obj prefix) (fun abs => select abs succeed)).

  Definition expect_cached key :=
    chain (find reg key) (fun hit =>
      match hit with Some x => succeed x | None => reject (failure r MissingPrefix) end).

  Definition relative_key abs name part : effect W O E := fun w out after =>
    exists full, payload strings w abs = Some full /\
      substring strings abs full 0
        (character_count full - (character_count name - character_count part)) w out after.

  Definition without_from key name level abs obj :=
    match first_part name with
    | None => succeed obj
    | Some part =>
        if level =? 0 then chain (prefix r key name part)
          (fun front => cleanup drop front (top front part))
        else chain (relative_key abs name part)
          (fun parent => cleanup drop parent (expect_cached parent))
    end.

  Definition with_from obj fromlist : effect W O E :=
    chain (fun w => presence (lookups (names ops)) Attribute obj (path_key r) w Propagate)
      (fun package => if package then handle_fromlist m obj fromlist else succeed obj).

  Definition choose key name level abs fromlist obj :=
    match present r fromlist with
    | None => without_from key name level abs obj
    | Some f => chain (truth reg f) (fun requested =>
        if requested then with_from obj f else without_from key name level abs obj)
    end.

  Definition requested key name globals level :=
    if level <? 0 then reject (failure r NegativeLevel)
    else if level =? 0 then absolute key name
    else resolve r globals name (Z.to_nat (level - 1)).

  (* Locals is part of the public signature. The built-in implementation
     ignores it even for a relative import. *)
  Definition import_object (key globals locals fromlist : option O) level :=
    trimmed (match key with
    | None => reject (failure r MissingName)
    | Some k => chain (checked_text r BadName k) (fun name =>
        chain (requested k name globals level) (fun abs =>
          select abs (choose k name level abs fromlist)))
    end).

  Definition import_bytes bytes globals locals fromlist level :=
    chain (decode_call (codec_ops ops) UTF8 None bytes) (fun key =>
      cleanup drop key (import_object (Some key) globals locals fromlist level)).

  Lemma miss_loads abs w out after :
    (forall r mid, find reg abs w r mid -> r = Returned None /\ mid = w) ->
    obtain abs w out after -> load abs w out after.
  Proof.
    intros Hmiss ([hit|e] & mid & Hget & Hnext).
    - destruct (Hmiss _ _ Hget) as [H ->]. by injection H as ->.
    - destruct Hget as (got & Hget & _). destruct (Hmiss _ _ Hget) as [H _]. discriminate.
  Qed.

  Lemma direct key s globals locals w x after :
    payload strings w key = Some s -> s <> [] -> first_part s = None ->
    import_object (Some key) globals locals None 0 w (Returned x) after ->
    exists mid, obtain key w (Returned x) mid /\ drops [key; x] None mid after.
  Proof.
    intros Htext Hnonempty Hplain (end_w & H & ->).
    rewrite chain_returned in H. destruct H as (t & mid & Ht & H).
    unfold checked_text in Ht. rewrite Htext in Ht.
    destruct Ht as [Ht ->]. injection Ht as ->.
    unfold requested in H. rewrite chain_returned in H.
    destruct H as (abs & ready & Ha & H).
    change (absolute key s w (Returned abs) ready) in Ha.
    destruct s; first done. destruct Ha as [Habs ->]. injection Habs as ->.
    unfold select in H. rewrite chain_returned in H.
    destruct H as (obj & mid & Hget & done & H & Hdrop).
    unfold choose, without_from in H. simpl in H. simpl in Hplain.
    rewrite Hplain in H. destruct H as [H ->]. injection H as ->. by exists mid.
  Qed.

  Lemma negative key s globals locals fromlist level w out after :
    payload strings w key = Some s -> level < 0 ->
    import_object (Some key) globals locals fromlist level w out after ->
    exists e mid, out = Raised e /\ failure r NegativeLevel w e mid /\ trim reg e mid after.
  Proof.
    intros Htext Hneg (done & (initial & start & H & Hnext) & Htrim).
    unfold checked_text in H. rewrite Htext in H. destruct H as [-> ->].
    destruct Hnext as (result & mid & H & Hnext).
    unfold requested in H. apply Z.ltb_lt in Hneg. rewrite Hneg in H.
    destruct H as (e & -> & H). destruct Hnext as [-> ->]. by exists e, mid.
  Qed.
End Import.
