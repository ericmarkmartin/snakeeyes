From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments.

(* The adapter receives only ordinary object arguments. The shape
   identifies two counts, never a callable or its current defaults.
   The first argument is the already evaluated callable. The remaining
   arguments are values in evaluation order followed by keyword keys. *)
Definition keyword_shape := (nat * nat)%type.
Definition shape_of {Id} (args : vector_args Id) : keyword_shape :=
  (positional_count args, length (vector_keys args)).
Definition pack_arguments {Id} (f : Id) (args : vector_args Id) :=
  f :: vector_values args ++ vector_keys args.

Definition unpack_arguments {Id} (shape : keyword_shape) (raw : list Id) :=
  match raw with
  | [] => None
  | f :: xs =>
      let n := shape.1 + shape.2 in
      if bool_decide (length xs = n + shape.2) then
        pair f <$> decode_vector shape.1 (take n xs) (drop n xs)
      else None
  end.

Section Packing.
  Context {Id : Type}.
  Implicit Types (args : vector_args Id) (f : Id).

  Lemma values_length args :
    length (vector_values args) = (shape_of args).1 + (shape_of args).2.
  Proof.
    by rewrite /shape_of /vector_values /positional_count /vector_keys length_app !length_fmap.
  Qed.

  Lemma unpack_packed f args :
    unpack_arguments (shape_of args) (pack_arguments f args) = Some (f,args).
  Proof.
    rewrite /pack_arguments /unpack_arguments -values_length length_app bool_decide_true //.
    by rewrite take_app_length drop_app_length decode_flattened.
  Qed.

  Lemma unpack_exact shape raw f args :
    unpack_arguments shape raw = Some (f,args) <->
      shape = shape_of args ∧ raw = pack_arguments f args.
  Proof.
    split; last by intros [-> ->]; apply unpack_packed.
    destruct raw as [|g xs]; first done. rewrite /unpack_arguments.
    case_bool_decide as Hlen; last done.
    intros (a & Hdecode & [= -> ->])%fmap_Some.
    apply decoded_exactly in Hdecode as (Hn & Hvs & Hks).
    rewrite /pack_arguments Hvs Hks take_drop. split; last done.
    rewrite /shape_of Hn Hks length_drop. destruct shape. cbn in *. f_equal. lia.
  Qed.

  Lemma pack_rows f (pos values keys : list Id) :
    length keys = length values ->
    let args := VectorArgs pos (zip keys values) in
    shape_of args = (length pos,length keys) ∧
    pack_arguments f args = f :: pos ++ values ++ keys.
  Proof.
    intros Hlen args. rewrite /args /shape_of /pack_arguments /positional_count
      /vector_values /vector_keys /= fst_zip ?snd_zip ?app_assoc; by try lia.
  Qed.
End Packing.

Section Adapter.
  Context {W Id : Type}.
  Variable service : Id -> vector_args Id -> effect W Id Id.
  Variable malformed : list Id -> effect W Id Id.

  (* A direct call to the adapter could have a malformed vector. The
     checked lowering never uses this separate runtime policy. *)
  Definition keyword_adapter shape (raw : list Id) :=
    match unpack_arguments shape raw with
    | Some (f,args) => service f args
    | None => malformed raw
    end.

  Lemma adapter_packed f args :
    keyword_adapter (shape_of args) (pack_arguments f args) = service f args.
  Proof. by rewrite /keyword_adapter unpack_packed. Qed.
End Adapter.
