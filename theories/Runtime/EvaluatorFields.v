From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import FrameScopes Evaluation.

(* Keep the other frame operations when installing an interpreter's
   choice of builtins and reference release. *)
Definition with_services {W A O E} (sc : scopes W A O E)
    (ambient : W -> option A -> O) (close : O -> option E -> W -> W -> Prop) : scopes W A O E := {|
  traces := traces sc;
  current := current sc;
  info := info sc;
  visible := visible sc;
  materialize := materialize sc;
  clear := clear sc;
  builtins := ambient;
  globals := globals sc;
  no_frame := no_frame sc;
  indirect := indirect sc;
  make_proxy := make_proxy sc;
  is_proxy := is_proxy sc;
  stored := stored sc;
  install := install sc;
  dicts := dicts sc;
  release := close
|}.

(* Supply an evaluator's code layout and reference service separately
   from its execution machinery. Only fields touched by compilation
   and its cleanup need adapting to a particular representation. *)
Section Fields.
  Context {W A O E : Type}.
  Variable ev : evaluator W A O E.
  Variable layout : W -> O -> option shape.
  Variable close : O -> option E -> W -> W -> Prop.
  Local Notation sc := (frames ev).

  Definition frame_services := with_services sc (builtins sc) close.

  Definition adapt : evaluator W A O E := {|
    frames := frame_services;
    code_shape := layout;
    dictionary := dictionary ev;
    mapping := mapping ev;
    cells := cells ev;
    find_builtins := find_builtins ev;
    module_dict := module_dict ev;
    make_defaults := make_defaults ev;
    make_names := make_names ev;
    reserve_vector := reserve_vector ev;
    populate := populate ev;
    free_vector := free_vector ev;
    construct := construct ev;
    prepare := prepare ev;
    dispatch := dispatch ev;
    activation := activation ev;
    executable := executable ev
  |}.
End Fields.

(* For code whose layout agrees, the caller checks the same argument
   conditions. Reusing the existing release operation preserves the
   evaluation relation itself for every environment. *)
Section Agreement.
  Context {W A O E : Type}.
  Variable ev : evaluator W A O E.
  Variable layout : W -> O -> option shape.

  Lemma same_arguments close w env p :
    layout w (compiled env) = code_shape ev w (compiled env) ->
    valid (adapt ev layout close) w env p ↔ valid ev w env p.
  Proof.
    intros H. unfold valid. cbn [adapt code_shape dictionary mapping cells]. by rewrite H.
  Qed.

  Lemma same_call env :
    eval_code (adapt ev layout (release (frames ev))) env = eval_code ev env.
  Proof. reflexivity. Qed.
End Agreement.
