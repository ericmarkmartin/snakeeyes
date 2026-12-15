From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Methods MethodArithmetic VectorArguments TypeCall.

(* A frame may be a positional list, a keyword vector, or two packed
   handles. The latter preserve the identities of the tuple and keyword
   dictionary across callbacks. *)
Definition packed_args (O : Type) := (option O * option O)%type.

Definition packed_form {W O} (members : W -> O -> list O) (empty : W -> O -> bool)
    (w : W) (args : packed_args O) :=
  type_arguments (match args.1 with None => [] | Some tuple => members w tuple end)
    (match args.2 with None => true | Some kwargs => empty w kwargs end).

Definition vector_form {O} (args : vector_args O) :=
  type_arguments (vector_positional args) (match vector_keywords args with [] => true | _ => false end).

Definition call_name : list Z := [95;95;99;97;108;108;95;95]%Z.
Definition init_name : list Z := [95;95;105;110;105;116;95;95]%Z.
Definition new_name : list Z := [95;95;110;101;119;95;95]%Z.

Section Methods.
  Context `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.

  Definition positional_frame t args := invoke_target methods args t.

  Definition vector_frame (keywords : Id -> vector_args Id -> effect W Id E) t args :=
    vector_function methods keywords (method_function t) (method_vector t args).

  Lemma positional_vector keywords t args :
    vector_frame keywords t (VectorArgs args []) = positional_frame t args.
  Proof. apply invoke_positional. Qed.

  Context {A : Type}.
  Variable invoke : method_target Id -> A -> effect W Id E.
  Variable key : list Z.
  Variable missing : Id -> effect W Id E.

  Definition call_prepared args t :=
    cleanup (drop_target methods) t (invoke t args).

  Definition framed_method x args : effect W Id E := λ w,
    match find_special (method_attrs methods) key w x with
    | None => missing x w
    | Some d => chain (prepare_target methods d x) (call_prepared args) w
    end.

  Lemma framed_direct d x args w t out after :
    find_special (method_attrs methods) key w x = Some d ->
    direct_target methods d x w = Some t ->
    framed_method x args w out after <-> call_prepared args t w out after.
  Proof.
    intros Hfield Hdirect. rewrite /framed_method Hfield /chain /prepare_target Hdirect.
    split.
    - intros (first & mid & [-> ->] & Hcall). done.
    - intros Hcall. by exists (Returned t), w.
  Qed.

  Lemma framed_getter_failure d x args w e after :
    find_special (method_attrs methods) key w x = Some d ->
    prepare_target methods d x w (Raised e) after ->
    framed_method x args w (Raised e) after.
  Proof. intros Hfield Hfail. rewrite /framed_method Hfield chain_raised. by left. Qed.
End Methods.

Section Positional.
  Context `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.

  Lemma framed_positional key missing :
    framed_method methods (positional_frame methods) key missing =
      invoke_or methods key missing.
  Proof. done. Qed.
End Positional.
