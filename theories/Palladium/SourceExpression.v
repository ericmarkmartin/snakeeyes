From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFields SourceSlots.

(* Checked constructors for the existing untyped syntax. They emit
   ordinary indexed operands. A missing or ambiguous slot rejects the
   construction before any runtime operation runs. *)
Module Source.
  Section Terms.
    Context {Name : Type} `{EqDecision Id}.
    Variable table : pools Id.

    Definition Constant (x : Id) : option (Expr.expression Name) :=
      Expr.Constant <$> constant_slot table x.
    Definition Literal (key : text) expected : option (Expr.expression Name) :=
      Expr.NameLiteral <$> literal_slot table key expected.
    Definition Global (key : text) expected : option (Expr.expression Name) :=
      Expr.Global <$> literal_slot table key expected.
    Definition Field (receiver : Expr.expression Name) (key : text) expected :=
      Expr.GetAttr receiver <$> Literal key expected.
  End Terms.
End Source.

Section Resolution.
  Context {W : Type} `{EqDecision Name, EqDecision Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Local Notation run := (evaluate api table locals).

  Lemma read_constant x e :
    Source.Constant table x = Some e ->
    x ∈ pool_roots table ∧
    ∀ mode w k fail, run mode e w k fail <-> k (ObjectValue x) w.
  Proof.
    intros (i & Hi & ->)%fmap_Some. apply constant_selected in Hi as [Hi Hroot].
    split; first done. intros mode w k fail. cbn [evaluate]. rewrite Hi. apply observe_success.
  Qed.

  (* The spelling can be used in every world in which the runtime
     supplies valid name evidence. The identity remains explicit. *)
  Definition resolved_literal key expected x :=
    identifies_literal table key expected x ∧ x ∈ pool_roots table ∧
    ∀ E (tm : text_model W Id E) w, names_valid tm w (name_literals table) ->
      valid_text key ∧ payload tm w x = Some key.

  Lemma resolve_literal key expected i :
    literal_slot table key expected = Some i ->
    ∃ x, name_ids (name_literals table) !! i = Some x ∧ resolved_literal key expected x.
  Proof.
    intros Hi. destruct (literal_selected _ _ _ _ Hi) as (x & Hslot & Hidentity).
    have Hname := name_index _ _ _ _ Hslot.
    exists x. split; first done. split; first done. split.
    - apply elem_of_app. right. by eapply list_elem_of_lookup_2.
    - intros E tm w Hnames. by eapply name_payload.
  Qed.

  Lemma read_literal key expected e :
    Source.Literal table key expected = Some e ->
    ∃ x, resolved_literal key expected x ∧
      ∀ mode w k fail, run mode e w k fail <-> k (ObjectValue x) w.
  Proof.
    intros (i & Hi & ->)%fmap_Some. destruct (resolve_literal _ _ _ Hi) as (x & Hx & Hkey).
    exists x. split; first done. intros mode w k fail. cbn [evaluate].
    rewrite Hx. apply observe_success.
  Qed.

  (* A global spelling identifies the key object, with no fact about
     the value that the runtime will find under that key. *)
  Theorem read_global key expected e :
    Source.Global table key expected = Some e ->
    ∃ x, resolved_literal key expected x ∧ ∀ mode w k fail,
      run mode e w k fail <->
      observe_effect mode (resolve_global api x) w (λ y, k (ObjectValue y)) fail.
  Proof.
    intros (i & Hi & ->)%fmap_Some. destruct (resolve_literal _ _ _ Hi) as (x & Hx & Hkey).
    exists x. split; first done. intros mode w k fail. cbn [evaluate]. unfold followed.
    rewrite Hx /= observe_success. apply observe_lift.
  Qed.

  (* Evaluate the receiver before lookup. It may call out, change the
     selected method, raise an exception or itself be a scalar. *)
  Theorem read_field receiver key expected e :
    Source.Field table receiver key expected = Some e ->
    ∃ x, resolved_literal key expected x ∧ ∀ mode w k fail,
      run mode e w k fail <->
      run mode receiver w (λ v mid,
        observe_effect mode (attribute_effect api v (ObjectValue x)) mid k fail) fail.
  Proof.
    intros (name & Hname & ->)%fmap_Some.
    destruct (read_literal _ _ _ Hname) as (x & Hkey & Hread).
    exists x. split; first done. intros mode w k fail.
    cbn [evaluate]. unfold followed. apply evaluate_continues. intros v mid. apply Hread.
  Qed.
End Resolution.
