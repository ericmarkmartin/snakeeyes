From Stdlib Require Import List.
From SnakeEyes.Runtime Require Import Result Indexed.
Import ListNotations.

Inductive projection := Keys | Values | Items.
Inductive source := Dict | Mapping.
Inductive collect := Project (src : source) (what : projection)
                  | SequenceList | SequenceTuple | ListTuple | DictCopy.
Inductive route := Storage (what : projection) | Method (what : projection)
                | IterateList | IterateTuple | CopyList | CopyDict.

Record collection_model (W O E : Type) := {
  arrays : array_model W O E;
  entries : W -> O -> option (list (O * O));
  exact_dict : W -> O -> bool;
  exact_array : array_kind -> W -> O -> bool;
  (* Allocation may re-enter before a built-in payload is read. The binding
     supplies the actual snapshot world and the resulting materialization. *)
  materialize : route -> O -> W -> W -> api_result O E -> W -> Prop;
  new_dict : W -> api_result O E -> W -> Prop;
  detach : O -> W -> W -> Prop;
  drop_entries : O -> W -> W -> Prop;
  build_set : bool -> option O -> W -> api_result O E -> W -> Prop;
  set_elements : bool -> W -> O -> option (list O)
}.
Arguments arrays {W O E} _.
Arguments entries {W O E} _.
Arguments exact_dict {W O E} _.
Arguments exact_array {W O E} _.
Arguments materialize {W O E} _.
Arguments new_dict {W O E} _.
Arguments detach {W O E} _.
Arguments drop_entries {W O E} _.
Arguments build_set {W O E} _.
Arguments set_elements {W O E} _.

Section Collections.
  Context {W O E : Type}.
  Variable model : collection_model W O E.

  Definition allowed op w obj :=
    match op with
    | Project Dict _ | DictCopy => exists pairs, entries model w obj = Some pairs
    | ListTuple => exists xs, contents (arrays model) ListPayload w obj = Some xs
    | _ => True
    end.

  Definition select_route op w obj :=
    match op with
    | Project Dict what => Some (Storage what)
    | Project Mapping what => if exact_dict model w obj then Some (Storage what) else Some (Method what)
    | SequenceList => Some IterateList
    | SequenceTuple => if exact_array model TuplePayload w obj then None
        else if exact_array model ListPayload w obj then Some CopyList else Some IterateTuple
    | ListTuple => Some CopyList
    | DictCopy => Some CopyDict
    end.

  Definition projected what after (pairs : list (O * O)) (xs : list O) :=
    match what with
    | Keys => xs = map fst pairs
    | Values => xs = map snd pairs
    | Items => Forall2 (fun kv pair =>
        contents (arrays model) TuplePayload after pair = Some [fst kv; snd kv]) pairs xs
    end.

  Definition result_shape path obj snapshot result after :=
    match path with
    | Storage what => exists pairs xs, entries model snapshot obj = Some pairs /\
        contents (arrays model) ListPayload after result = Some xs /\ projected what after pairs xs
    | Method _ | IterateList => exact_array model ListPayload after result = true
    | IterateTuple => exact_array model TuplePayload after result = true
    | CopyList => exists xs, contents (arrays model) ListPayload snapshot obj = Some xs /\
        contents (arrays model) TuplePayload after result = Some xs
    | CopyDict => exact_dict model after result = true /\ result <> obj
    end.

  Definition collect_call op obj w out after :=
    match select_route op w obj with
    | None => out = Returned obj /\ after = w
    | Some path => exists snapshot, materialize model path obj w snapshot out after /\
        match out with
        | Returned result => result_shape path obj snapshot result after
        | Raised _ => True
        end
    end.

  Lemma reuse_tuple obj w out after :
    exact_array model TuplePayload w obj = true ->
    collect_call SequenceTuple obj w out after -> out = Returned obj /\ after = w.
  Proof. intros H. unfold collect_call, select_route. rewrite H. auto. Qed.

  Definition dict_new_call w out after :=
    new_dict model w out after /\ match out with
    | Returned obj => exact_dict model after obj = true /\ entries model after obj = Some []
    | Raised _ => True
    end.

  (* Releasing keys or values can put new entries into the same dictionary. *)
  Definition clear_dict obj w after :=
    exists mid, detach model obj w mid /\ entries model mid obj = Some [] /\
      drop_entries model obj mid after.

  Definition set_call frozen input w out after :=
    build_set model frozen input w out after /\ match out with
    | Returned obj => exists xs, set_elements model frozen after obj = Some xs /\
        (input = None -> xs = [])
    | Raised _ => True
    end.
End Collections.
