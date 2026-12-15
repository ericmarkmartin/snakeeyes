From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects Dispatch Operators OperatorSlots
  Methods MethodComparison MethodOverload.

Inductive numeric_method := Arithmetic (op : binary_operator) | DivmodMethod | PowerMethod.
Inductive method_side := ForwardMethod | ReverseMethod | InPlaceMethod.

Definition numeric_name method side : list Z :=
  ([95;95] ++
   match side with ForwardMethod => [] | ReverseMethod => [114] | InPlaceMethod => [105] end ++
   match method with
   | Arithmetic Add => [97;100;100]
   | Arithmetic Subtract => [115;117;98]
   | Arithmetic Multiply => [109;117;108]
   | Arithmetic MatrixMultiply => [109;97;116;109;117;108]
   | Arithmetic FloorDivide => [102;108;111;111;114;100;105;118]
   | Arithmetic TrueDivide => [116;114;117;101;100;105;118]
   | Arithmetic Remainder => [109;111;100]
   | Arithmetic Lshift => [108;115;104;105;102;116]
   | Arithmetic Rshift => [114;115;104;105;102;116]
   | Arithmetic BitAnd => [97;110;100]
   | Arithmetic BitXor => [120;111;114]
   | Arithmetic BitOr => [111;114]
   | DivmodMethod => [100;105;118;109;111;100]
   | PowerMethod => [112;111;119]
   end ++ [95;95])%Z.

Definition requested_method request :=
  match request with Binary op _ => Arithmetic op | Divmod => DivmodMethod end.

Definition graph_types `{Countable Id} {W Slot E}
    (attrs : attribute_model W Id Slot E) : operator_types W Id := {|
  same_operand_type := λ w x y, match graph attrs w !! x, graph attrs w !! y with
    | Some (Some l), Some (Some r) => bool_decide (class_id l = class_id r)
    | _, _ => false end;
  derived_operand := λ w x y, match graph attrs w !! x, graph attrs w !! y with
    | Some (Some l), Some (Some r) =>
        bool_decide (class_id l ≠ class_id r /\ class_id l ∈ ancestors attrs w (class_id r))
    | _, _ => false end
|}.

Record numeric_protocol (W Id E : Type) := NumericProtocol {
  slot_types : operator_types W Id;
  uses_shared_slot : numeric_method -> W -> Id -> bool;
  overloads : overload_model W Id E;
  numeric_results : comparison_protocol W Id E;
  missing_numeric : list Z -> Id -> W -> E -> W -> Prop
}.
Arguments slot_types {W Id E} _.
Arguments uses_shared_slot {W Id E} _.
Arguments overloads {W Id E} _.
Arguments numeric_results {W Id E} _.
Arguments missing_numeric {W Id E} _.

(* These choices concern one shared Python slot. The outer dispatcher
   has already filtered duplicate effective handlers. *)
Inductive method_order := NoMethod | OnlyReverse | OnlyForward | ForwardThenReverse | CheckOverride.

Section Arithmetic.
  Context `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : numeric_protocol W Id E.
  Variable method : numeric_method.
  Local Notation marker := (declined_object (numeric_results protocol)).
  Local Notation release := (release_comparison (numeric_results protocol)).
  Local Notation inspect := (inspect_result (numeric_results protocol)).
  Local Notation same := (same_operand_type (slot_types protocol)).
  Local Notation derived := (derived_operand (slot_types protocol)).
  Local Notation shared := (uses_shared_slot protocol method).
  Local Notation forward := (numeric_name method ForwardMethod).
  Local Notation reverse := (numeric_name method ReverseMethod).

  Definition numeric_order x y w :=
    let try_right := negb (same w x y) && shared w y in
    if shared w x then
      if try_right then if derived w x y then CheckOverride else ForwardThenReverse
      else OnlyForward
    else if try_right then OnlyReverse else NoMethod.

  Lemma same_type_forward x y w :
    same w x y = true -> shared w x = true -> numeric_order x y w = OnlyForward.
  Proof. intros Hsame Hx. by rewrite /numeric_order Hsame Hx. Qed.

  Lemma shared_subclass x y w :
    same w x y = false -> shared w x = true -> shared w y = true ->
    derived w x y = true -> numeric_order x y w = CheckOverride.
  Proof. intros Hsame Hx Hy Hsub. by rewrite /numeric_order Hsame Hx Hy Hsub. Qed.

  Definition invoke_or key (absent : Id -> effect W Id E) x args : effect W Id E :=
    λ w, match find_special (method_attrs methods) key w x with
    | None => absent x w
    | Some d => selected_call methods args d x w
    end.

  (* vectorcall_maybe declines a missing method. Once a descriptor is
     found, an exception from its getter or method body propagates. *)
  Definition maybe_numeric key x y :=
    invoke_or key (λ _, succeed marker) x [y].

  Definition retry_call (first : effect W Id E) (retry : W -> Id -> bool)
      (next : effect W Id E) :=
    chain first (λ value w out after, if retry w value then
      exists mid, release value None w mid /\ next mid out after
      else succeed value w out after).

  (* The equality of the current classes is checked again immediately
     after __op__. A callback can change a compatible object's class. *)
  Definition retry_left x y w v := bool_decide (v = marker) && negb (same w x y).
  Definition retry_right (_ : W) v := bool_decide (v = marker).

  Definition forward_call again x y :=
    retry_call (maybe_numeric forward x y) (retry_left x y)
      (if again then maybe_numeric reverse y x else succeed marker).

  Definition reverse_first x y :=
    retry_call (maybe_numeric reverse y x) retry_right (forward_call false x y).

  Definition after_override x y (changed : bool) :=
    if changed then reverse_first x y else forward_call true x y.

  Definition dispatch_order order x y : effect W Id E :=
    match order with
    | NoMethod => succeed marker
    | OnlyReverse => maybe_numeric reverse y x
    | OnlyForward => forward_call false x y
    | ForwardThenReverse => forward_call true x y
    | CheckOverride => chain (overloaded (overloads protocol) reverse x y) (after_override x y)
    end.

  Definition shared_call x y : effect W Id E :=
    λ w, dispatch_order (numeric_order x y w) x y w.

  Definition arithmetic_attempt x y := chain (shared_call x y) inspect.

  Definition required_numeric key x args :=
    special_call methods key (missing_numeric protocol key) args x.

  Lemma required_exact key x args w out after :
    required_numeric key x args w out after <->
    invoke_or key (λ obj, reject (missing_numeric protocol key obj)) x args w out after.
  Proof.
    rewrite /required_numeric /special_call /invoke_or.
    destruct (find_special _ _ _ _) as [d|] eqn:Hlookup.
    - split; [by apply (known_slot Hlookup)|by intros Hcall; eapply Dispatch; eassumption].
    - split; first by apply (missing_slot Hlookup).
      intros (e & -> & Herror). by apply Missing.
  Qed.

  Definition inplace_attempt x y :=
    chain (required_numeric (numeric_name method InPlaceMethod) x [y]) inspect.

  Lemma retry_accepted first retry next w v mid :
    first w (Returned v) mid -> retry mid v = false ->
    retry_call first retry next w (Returned v) mid.
  Proof.
    intros Hcall Hkeep. exists (Returned v), mid. split; first done. by rewrite Hkeep.
  Qed.

  Lemma retry_failed first retry next w e after :
    first w (Raised e) after -> retry_call first retry next w (Raised e) after.
  Proof. intros Hcall. by exists (Raised e), after. Qed.

  Lemma right_declines x y w mid next out after :
    maybe_numeric reverse y x w (Returned marker) mid -> release marker None mid next ->
    forward_call false x y next out after -> reverse_first x y w out after.
  Proof.
    intros Hraw Hdrop Hnext. exists (Returned marker), mid. split; first done.
    rewrite /retry_right bool_decide_true //.
    by exists next.
  Qed.

  Lemma became_same_type x y w mid :
    maybe_numeric forward x y w (Returned marker) mid -> same mid x y = true ->
    forward_call true x y w (Returned marker) mid.
  Proof.
    intros Hraw Hsame. apply retry_accepted; first done.
    by rewrite /retry_left Hsame Bool.andb_false_r.
  Qed.

  Lemma getter_propagates key d x y w e after :
    find_special (method_attrs methods) key w x = Some d ->
    prepare_target methods d x w (Raised e) after ->
    maybe_numeric key x y w (Raised e) after.
  Proof.
    intros Hlookup Hget. rewrite /maybe_numeric /invoke_or Hlookup.
    unfold selected_call. by exists (Raised e), after.
  Qed.
End Arithmetic.
