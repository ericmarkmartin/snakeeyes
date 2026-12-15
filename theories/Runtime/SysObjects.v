From Stdlib Require Import List ssreflect.
From SnakeEyes.Runtime Require Import Result Effects OnError Text Dictionary Lookup Mutation
  Names Indexed Collections.
Import ListNotations.

Record system (W O E : Type) := {
  sysdict : W -> option O;
  fields : name_model W O E;
  tables : table_model W O E;
  storage : collection_model W O E;
  xoptions_key : O;
  warnoptions_key : O;
  release : O -> option E -> W -> W -> Prop;
  clear : E -> W -> W -> Prop;
  missing_sys : W -> E -> W -> Prop
}.
Arguments sysdict {W O E} _.
Arguments fields {W O E} _.
Arguments tables {W O E} _.
Arguments storage {W O E} _.
Arguments xoptions_key {W O E} _.
Arguments warnoptions_key {W O E} _.
Arguments release {W O E} _.
Arguments clear {W O E} _.
Arguments missing_sys {W O E} _.

Section Attributes.
  Context {W O E : Type}.
  Variable m : system W O E.
  Let ns := fields m.
  Let items := storage m.
  Let lists := arrays items.

  Definition lookup key : effect W (option O) E := fun w =>
    match sysdict m w with
    | Some d => lookup_value (dictionaries ns) d key w
    | None => succeed None w
    end.

  (* The old indicator is temporarily detached for the whole lookup,
     including any unraisable reporting. Restore it before dropping
     the temporary reference on a hit. *)
  Definition get_object key err w result after :=
    match sysdict m w with
    | None => result = None /\ after = w
    | Some d => exists out mid, name_lookup ns DictName d key w out mid /\
        match out with
        | Returned None => result = None /\ after = mid
        | Returned (Some x) => result = Some x /\ release m x err mid after
        | Raised e => result = None /\ report (lookups ns) e mid after
        end
    end.

  (* PyDict_Pop discards the actual resident key and its value. A miss
     succeeds, while a failed key comparison propagates the exception. *)
  Definition pop d key : effect W unit E :=
    chain (find_key (tables m) Dictionary d key) (fun found =>
      match found with
      | None => succeed tt
      | Some resident => fun w out after =>
          out = Returned tt /\ remove_key (tables m) d resident w after
      end).

  Definition write key value : effect W unit E := fun w =>
    match sysdict m w with
    | None => reject (missing_sys m) w
    | Some d =>
        match value with
        | None => pop d key w
        | Some _ => write_call (writes ns) DictWrite d key value w
        end
    end.

  Definition set_object key value :=
    with_name ns (match value with Some _ => Intern | None => Decode end)
      key (fun obj => write obj value).

  Definition create_options :=
    chain (dict_new_call items) (fun d =>
      on_error (release m) d (chain (write (xoptions_key m) (Some d)) (fun _ => succeed d))).

  Definition options_from (hit : option O) : effect W O E := fun w =>
    match hit with
    | None => create_options w
    | Some x =>
        match entries items w x with
        | Some _ => succeed x w
        | None => chain (cleanup (release m) x (succeed tt)) (fun _ => create_options) w
        end
    end.

  Definition options : effect W O E := fun w out after =>
    exists mid, chain (lookup (xoptions_key m)) options_from w out mid /\
      match out with
      | Returned obj => release m obj None mid after
      | Raised _ => after = mid
      end.

  (* A finalizer on the old non-dictionary value can replace or remove
     the fresh dictionary while it is being installed. Only use the
     borrowed interface if successful results remain rooted. *)
  Definition retained (live : W -> O -> Prop) w :=
    forall obj after, options w (Returned obj) after -> live after obj.

  (* Full-slice deletion clears the list before releasing the previous
     elements, last to first. A finalizer may repopulate the list. *)
  Definition clear_list obj w after :=
    match contents lists ListPayload w obj with
    | None => after = w
    | Some xs => exists mid, committed lists obj w [] mid /\
        release_all (release m) (rev xs) None mid after
    end.

  Definition reset w after :=
    exists out mid, lookup (warnoptions_key m) w out mid /\
      match out with
      | Raised e => clear m e mid after
      | Returned None => after = mid
      | Returned (Some x) => exists done,
          clear_list x mid done /\ release m x None done after
      end.

  Lemma lookup_error d key err w result after :
    sysdict m w = Some d ->
    (forall item mid, ~ name_lookup ns DictName d key w (Returned item) mid) ->
    get_object key err w result after -> result = None /\
    exists e mid, name_lookup ns DictName d key w (Raised e) mid /\ report (lookups ns) e mid after.
  Proof.
    intros Hd Hfail. unfold get_object. rewrite Hd.
    intros ([item|e] & mid & Hlookup & H); first by exfalso; apply (Hfail item mid).
    destruct H as [-> Hreport]. split; first done. by exists e, mid.
  Qed.

  Lemma absent_delete d key w out after :
    sysdict m w = Some d ->
    (forall r mid, find_key (tables m) Dictionary d key w r mid ->
      r = Returned None /\ mid = w) ->
    write key None w out after -> out = Returned tt /\ after = w.
  Proof.
    intros Hd Hmiss. unfold write. rewrite Hd.
    intros (r & mid & Hget & H). destruct (Hmiss _ _ Hget) as [-> ->]. done.
  Qed.

  Lemma existing_options w x pairs out after :
    (forall r mid, lookup (xoptions_key m) w r mid -> r = Returned (Some x) /\ mid = w) ->
    entries items w x = Some pairs -> options w out after ->
    out = Returned x /\ release m x None w after.
  Proof.
    intros Hlookup Hdict (end_w & (r & mid & Hget & H) & Hrelease).
    destruct (Hlookup _ _ Hget) as [-> ->]. simpl in H. rewrite Hdict in H.
    destruct H as [-> ->]. done.
  Qed.

  Lemma reset_list obj xs w after :
    (forall r mid, lookup (warnoptions_key m) w r mid -> r = Returned (Some obj) /\ mid = w) ->
    contents lists ListPayload w obj = Some xs -> reset w after ->
    exists empty done, contents lists ListPayload empty obj = Some [] /\
      release_all (release m) (rev xs) None empty done /\ release m obj None done after.
  Proof.
    intros Hhit Hlist (r & mid & Hget & H). destruct (Hhit _ _ Hget) as [-> ->].
    destruct H as (done & H & Hrelease). unfold clear_list in H. rewrite Hlist in H.
    destruct H as (empty & [_ Hempty] & Hitems). by exists empty, done.
  Qed.
End Attributes.
