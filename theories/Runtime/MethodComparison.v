From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects Methods Text
  Operators Calls Comparison.

Definition comparison_name op : list Z :=
  ([95;95] ++ match op with
    | Less => [108;116] | LessEqual => [108;101]
    | Equal => [101;113] | Unequal => [110;101]
    | Greater => [103;116] | GreaterEqual => [103;101]
    end ++ [95;95])%Z.

(* This profile implements a Python class's generic rich comparison
   slot. Native types can use comparison_model directly. *)
Record comparison_protocol (W Id E : Type) := {
  has_comparison : W -> Id -> bool;
  boolean_object : bool -> Id;
  declined_object : Id;
  text_view : W -> Id -> option text;
  check_depth : effect W unit E;
  clear_lookup_error : E -> W -> W -> Prop;
  release_comparison : Id -> option E -> W -> W -> Prop;
  unsupported_order : comparison -> Id -> Id -> W -> E -> W -> Prop;
  result_truth : Id -> effect W bool E
}.
Arguments has_comparison {W Id E} _.
Arguments boolean_object {W Id E} _.
Arguments declined_object {W Id E} _.
Arguments text_view {W Id E} _.
Arguments check_depth {W Id E} _.
Arguments clear_lookup_error {W Id E} _.
Arguments release_comparison {W Id E} _.
Arguments unsupported_order {W Id E} _.
Arguments result_truth {W Id E} _.

Inductive comparison_route (Id : Type) :=
| NoComparisonSlot
| NoComparisonMethod
| ComparisonDescriptor (d : Id).
Arguments NoComparisonSlot {Id}.
Arguments NoComparisonMethod {Id}.
Arguments ComparisonDescriptor {Id} _.

Section Protocol.
  Context {W Slot E : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : comparison_protocol W Id E.
  Local Notation attrs := (method_attrs methods).
  Local Notation declined := (declined_object protocol).
  Local Notation release := (release_comparison protocol).

  Definition right_priority w x y :=
    match graph attrs w !! x, graph attrs w !! y with
    | Some (Some l), Some (Some r) =>
        bool_decide (class_id l ≠ class_id r /\ class_id l ∈ ancestors attrs w (class_id r)) &&
          has_comparison protocol w y
    | _, _ => false
    end.

  Lemma priority_from_classes w x y l r :
    object_at (graph attrs w) x l -> object_at (graph attrs w) y r ->
    right_priority w x y = true <->
      class_id l ≠ class_id r /\ class_id l ∈ ancestors attrs w (class_id r) /\
      has_comparison protocol w y = true.
  Proof.
    intros Hx Hy. rewrite /right_priority Hx Hy Bool.andb_true_iff bool_decide_eq_true. tauto.
  Qed.

  Definition lookup_comparison op w x :=
    if has_comparison protocol w x then
      match find_special attrs (comparison_name op) w x with
      | Some d => ComparisonDescriptor d
      | None => NoComparisonMethod
      end
    else NoComparisonSlot.

  Lemma found_comparison op w x d :
    lookup_comparison op w x = ComparisonDescriptor d <->
    has_comparison protocol w x = true /\
      find_special attrs (comparison_name op) w x = Some d.
  Proof.
    rewrite /lookup_comparison. destruct (has_comparison protocol w x),
      (find_special attrs (comparison_name op) w x); naive_solver.
  Qed.

  Definition consume_decline : effect W (option Id) E :=
    λ w out after, out = Returned None /\ release declined None w after.

  Definition inspect_result value : effect W (option Id) E :=
    if bool_decide (value = declined) then consume_decline else succeed (Some value).

  Definition compare_target other t :=
    chain (cleanup (drop_target methods) t (invoke_target methods [other] t)) inspect_result.

  (* The pinned slot suppresses lookup failures, including a descriptor
     getter that raises. A raised method body, after successful lookup,
     instead propagates its exception. *)
  Definition compare_descriptor d x other : effect W (option Id) E :=
    λ w out after, exists prepared first, prepare_target methods d x w prepared first /\
      match prepared with
      | Raised e => exists ready, clear_lookup_error protocol e first ready /\
          consume_decline ready out after
      | Returned t => compare_target other t first out after
      end.

  Definition method_attempt op x y : effect W (option Id) E :=
    λ w, match lookup_comparison op w x with
    | NoComparisonSlot => succeed None w
    | NoComparisonMethod => consume_decline w
    | ComparisonDescriptor d => compare_descriptor d x y w
    end.

  Definition method_comparisons : comparison_model W Id E := {|
    identical := λ x y, bool_decide (x = y);
    truth_object := boolean_object protocol;
    not_implemented := declined;
    unicode_view := text_view protocol;
    enter_comparison := check_depth protocol;
    prefer_reverse := right_priority;
    try_compare := method_attempt;
    unsupported := unsupported_order protocol;
    truth_and_release := λ obj, cleanup release obj (result_truth protocol obj)
  |}.

  Lemma target_accepted other t w v after :
    compare_target other t w (Returned (Some v)) after <->
    v ≠ declined /\ exists mid, invoke_target methods [other] t w (Returned v) mid /\
      drop_target methods t None mid after.
  Proof.
    rewrite /compare_target chain_returned /cleanup /=. split.
    - intros (value & next & (mid & Hcall & Hdrop) & Hinspect).
      rewrite /inspect_result in Hinspect. revert Hinspect.
      case_bool_decide; first by intros [Hbad _]; discriminate.
      intros [He ->]. injection He as <-. by split; [done|exists mid].
    - intros [Hvalue (mid & Hcall & Hdrop)]. exists v, after.
      split; first by exists mid. by rewrite /inspect_result bool_decide_false.
  Qed.

  Lemma target_declined other t w after :
    compare_target other t w (Returned None) after <->
    exists mid next, invoke_target methods [other] t w (Returned declined) mid /\
      drop_target methods t None mid next /\ release declined None next after.
  Proof.
    rewrite /compare_target chain_returned /cleanup /=. split.
    - intros (value & next & (mid & Hcall & Hdrop) & Hinspect).
      rewrite /inspect_result in Hinspect. revert Hinspect.
      case_bool_decide as Hvalue; last by intros [Hbad _]; discriminate.
      subst value. intros [_ Hrelease]. by exists mid, next.
    - intros (mid & next & Hcall & Hdrop & Hrelease).
      exists declined, next. split; first by exists mid.
      by rewrite /inspect_result bool_decide_true.
  Qed.

  Lemma target_raised other t w e after :
    compare_target other t w (Raised e) after <->
    exists mid, invoke_target methods [other] t w (Raised e) mid /\
      drop_target methods t (Some e) mid after.
  Proof.
    rewrite /compare_target chain_raised /cleanup /=. split; last by left.
    intros [Hcall|(value & mid & _ & Hinspect)]; first done.
    rewrite /inspect_result in Hinspect. revert Hinspect.
    case_bool_decide; intros [Hbad _]; discriminate.
  Qed.

  Lemma descriptor_failure d x y w e first ready after :
    prepare_target methods d x w (Raised e) first ->
    clear_lookup_error protocol e first ready -> release declined None ready after ->
    compare_descriptor d x y w (Returned None) after.
  Proof.
    intros Hprep Hclear Hdrop. exists (Raised e), first.
    split; first done. by exists ready.
  Qed.

  Lemma descriptor_raised d x y w e after :
    compare_descriptor d x y w (Raised e) after <->
    exists t first mid, prepare_target methods d x w (Returned t) first /\
      invoke_target methods [y] t first (Raised e) mid /\
      drop_target methods t (Some e) mid after.
  Proof.
    split.
    - intros ([t|err] & first & Hprep & Hrest).
      + apply target_raised in Hrest as (mid & Hcall & Hdrop). by exists t, first, mid.
      + destruct Hrest as (ready & _ & Hbad & _). discriminate.
    - intros (t & first & mid & Hprep & Hcall & Hdrop).
      exists (Returned t), first. split; first done. apply target_raised. by exists mid.
  Qed.

  Lemma direct_comparison op x y w d t out after :
    lookup_comparison op w x = ComparisonDescriptor d ->
    direct_target methods d x w = Some t ->
    method_attempt op x y w out after <-> compare_target y t w out after.
  Proof.
    intros Hlookup Htarget.
    rewrite /method_attempt Hlookup /compare_descriptor /prepare_target Htarget /succeed.
    split; [by intros (r & first & [-> ->] & Hcall)|intros Hcall; by exists (Returned t), w].
  Qed.

  Lemma result_tested obj w out after :
    truth_and_release method_comparisons obj w out after <->
    exists mid, result_truth protocol obj w out mid /\ release obj (pending out) mid after.
  Proof. done. Qed.
End Protocol.
