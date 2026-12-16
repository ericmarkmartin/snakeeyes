From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionSequence ExpressionInterop ArgumentSequence KeywordPack.

(* One expression for the callable and each supplied value. Keyword
   labels are code-name slots. They are never looked up as globals. *)
Record keyword_call (Name : Type) := KeywordCall {
  invoked : Expr.expression Name;
  supplied : list (Expr.expression Name);
  labelled : list (nat * Expr.expression Name)
}.
Arguments KeywordCall {Name} _ _ _.
Arguments invoked {Name} _.
Arguments supplied {Name} _.
Arguments labelled {Name} _.

Definition site_shape {Name} (site : keyword_call Name) : keyword_shape :=
  (length (supplied site), length (labelled site)).
Fixpoint read_labels {Id} (names : code_names Id) (slots : list nat) : option (code_names Id) :=
  match slots with
  | [] => Some []
  | i :: rest =>
      match name_at names i, read_labels names rest with
      | Some entry, Some xs => Some (entry :: xs)
      | _, _ => None
      end
  end.

Definition emit_keywords {Name} (adapter : nat) (site : keyword_call Name) :=
  Expr.Call (Expr.Constant adapter)
    (invoked site :: supplied site ++ (labelled site).*2 ++
     (Expr.NameLiteral <$> (labelled site).*1)).
Definition lower_keywords {Id Name} (table : pools Id) adapter (site : keyword_call Name) :=
  match constants table !! adapter, read_labels (name_literals table) (labelled site).*1 with
  | Some _, Some labels =>
      if bool_decide (NoDup labels.*2) then Some (emit_keywords adapter site) else None
  | _, _ => None
  end.

Section Labels.
  Context {Id : Type}.
  Implicit Types (ns labels : code_names Id) (slots : list nat).

  Lemma labels_selected ns slots labels :
    read_labels ns slots = Some labels <->
    Forall2 (λ i e, name_at ns i = Some e) slots labels.
  Proof.
    induction slots as [|i slots IH] in labels |- *.
    - destruct labels; [by split; constructor|by split; [done|inversion 1]].
    - destruct labels as [|e labels].
      + cbn [read_labels]. destruct (name_at ns i), (read_labels ns slots);
          (split; [done|inversion 1]).
      + rewrite Forall2_cons -IH. cbn [read_labels].
        destruct (name_at ns i), (read_labels ns slots); naive_solver.
  Qed.

  Lemma labels_rooted table slots labels :
    read_labels (name_literals table) slots = Some labels ->
    Forall (λ x, x ∈ pool_roots table) (name_ids labels).
  Proof.
    intros H%labels_selected. induction H as [|i [x key] slots labels Hi _ IH]; first done.
    constructor; last done. apply elem_of_app. right.
    by eapply list_elem_of_lookup_2, name_index.
  Qed.
End Labels.

Section Source.
  Context {W Id : Type} `{EqDecision Name}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable service : Id -> vector_args Id -> effect W Id Id.
  Local Notation eval mode := (evaluate api table locals mode).
  Local Notation keys := (name_literals table).

  Definition provides_adapter adapter shape :=
    ∀ f args, shape_of args = shape ->
    ∀ w r u, call_object api adapter (pack_arguments f args) w r u <-> service f args w r u.

  (* The independent source semantics calls the service directly.
     It evaluates the callee before all values, positional values
     before keyword values, and stops at the first exception. *)
  Definition keyword_effect f pos values labels :=
    match f, as_objects pos, as_objects values with
    | ObjectValue fn, Some xs, Some ys =>
        lift_value ObjectValue (service fn (VectorArgs xs (zip (name_ids labels) ys)))
    | _, _, _ => impossible_effect
    end.
  Definition evaluate_keywords mode site labels :=
    followed (eval mode (invoked site)) (λ f,
      followed (evaluate_all (eval mode) (supplied site)) (λ xs,
        followed (evaluate_all (eval mode) (labelled site).*2) (λ ys,
          observe_effect mode (keyword_effect f xs ys labels)))).

  Lemma evaluate_labels mode slots labels w post fail :
    read_labels keys slots = Some labels ->
    (evaluate_all (eval mode) (Expr.NameLiteral <$> slots) w post fail <->
      post (ObjectValue <$> name_ids labels) w).
  Proof.
    intros H%labels_selected. induction H as [|i [x key] slots labels Hi _ IH] in post |- *;
      first done.
    cbn [fmap list_fmap evaluate_all evaluate]. unfold followed.
    by rewrite (name_index _ _ _ _ Hi) observe_success IH.
  Qed.

  Lemma packed_observation mode adapter (site : keyword_call Name) labels f xs ys w post fail :
    read_labels keys (labelled site).*1 = Some labels ->
    provides_adapter adapter (site_shape site) ->
    length xs = length (supplied site) -> length ys = length (labelled site).*2 ->
    (observe_effect mode (call_effect api (ObjectValue adapter)
        (f :: xs ++ ys ++ (ObjectValue <$> name_ids labels))) w post fail <->
      observe_effect mode (keyword_effect f xs ys labels) w post fail).
  Proof.
    intros Hlabels Hservice Hx Hy.
    apply labels_selected, Forall2_length in Hlabels.
    rewrite length_fmap in Hlabels. rewrite length_fmap in Hy.
    destruct f as [fn|z]; last done. unfold call_effect, keyword_effect.
    cbn [as_objects]. rewrite !as_objects_app as_objects_values.
    destruct (as_objects xs) as [pos|] eqn:Hp; last done.
    destruct (as_objects ys) as [vs|] eqn:Hv; last done.
    apply as_objects_length in Hp,Hv.
    have Hks : length (name_ids labels) = length vs by rewrite /name_ids length_fmap Hv Hy Hlabels.
    destruct (pack_rows fn pos vs (name_ids labels) Hks) as [Hshape Hraw].
    cbn [fmap option_fmap]. rewrite !observe_lift -Hraw.
    apply observe_same, Hservice. by rewrite Hshape Hks Hv Hy Hp Hx.
  Qed.

  Theorem emit_keywords_correct mode adapter slot site labels w post fail :
    constants table !! slot = Some adapter ->
    read_labels keys (labelled site).*1 = Some labels ->
    provides_adapter adapter (site_shape site) ->
    (eval mode (emit_keywords slot site) w post fail <->
      evaluate_keywords mode site labels w post fail).
  Proof.
    intros Hslot Hlabels Hservice. unfold emit_keywords, evaluate_keywords.
    cbn [evaluate evaluate_all]. unfold followed. rewrite Hslot observe_success.
    apply evaluate_continues. intros f mid.
    rewrite (evaluate_all_app _ (evaluate_continues _ _ _ _)).
    apply evaluate_all_length; first apply evaluate_continues. intros xs t Hx.
    rewrite (evaluate_all_app _ (evaluate_continues _ _ _ _)).
    apply evaluate_all_length; first apply evaluate_continues. intros ys u Hy.
    rewrite (evaluate_labels _ _ _ _ _ _ Hlabels).
    by apply (packed_observation _ _ site).
  Qed.
  (* The checker rejects missing constants and name slots, and
     repeated spellings even if their object identities differ. *)
  Theorem lower_keywords_sound slot site e :
    lower_keywords table slot site = Some e ->
    ∃ adapter labels, constants table !! slot = Some adapter ∧
      read_labels keys (labelled site).*1 = Some labels ∧ NoDup labels.*2 ∧
      Forall (λ x, x ∈ pool_roots table) (name_ids labels) ∧
      (provides_adapter adapter (site_shape site) -> ∀ mode w post fail,
        eval mode e w post fail <-> evaluate_keywords mode site labels w post fail).
  Proof.
    unfold lower_keywords.
    destruct (constants table !! slot) as [adapter|] eqn:Hslot; last done.
    destruct (read_labels keys (labelled site).*1) as [labels|] eqn:Hlabels; last done.
    case_bool_decide as Hkeys; last done. intros [= <-]. exists adapter,labels.
    split; first done. split; first done. split; first done. split.
    - by eapply labels_rooted.
    - intros Hservice mode w post fail. by apply (emit_keywords_correct mode adapter).
  Qed.
End Source.
