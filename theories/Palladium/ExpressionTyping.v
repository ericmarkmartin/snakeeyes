From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership.

(* A semantic refinement is indexed by the actual world and stack,
   so it can relate aliases or a callee to earlier evaluations. It
   must cover every possible result of the next operation. The
   resource contract is a separate premise from the pure relation. *)
Section Typing.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation action := (instruction_effect api table inputs).
  Local Notation support stack op w :=
    (supports_expression γ heap policy (active_roots table inputs stack) w (action op stack)).

  Inductive expression_typed : list (datum Id) -> list instruction -> W -> Prop :=
  | TypeResult v w :
      post (Returned v) w -> expression_typed [v] [] w
  | TypeInstruction stack op code w :
      (⊢ support stack op w) ->
      (∀ v after, action op stack w (Returned v) after ->
        expression_typed (v :: drop (arity op) stack) code after) ->
      (∀ e after, action op stack w (Raised e) after -> post (Raised e) after) ->
      expression_typed stack (op :: code) w.

  (* An exact effect at this entry point is enough. No determinism of
     the same instruction in any other world is assumed. *)
  Lemma type_known stack op code w r after :
    (⊢ support stack op w) ->
    effect_at (action op stack) w r after ->
    match r with
    | Returned v => expression_typed (v :: drop (arity op) stack) code after
    | Raised e => post (Raised e) after
    end ->
    expression_typed stack (op :: code) w.
  Proof.
    intros Hsupport Hknown Hnext. constructor; first done.
    - intros v mid Hr. apply Hknown in Hr as [<- <-]. done.
    - intros e mid Hr. apply Hknown in Hr as [<- <-]. done.
  Qed.

  Lemma type_local stack code w i v :
    inputs !! i = Some v ->
    expression_typed (v :: stack) code w ->
    expression_typed stack (ReadLocal i :: code) w.
  Proof.
    intros Hi Hnext. eapply type_known with (r := Returned v) (after := w); last exact Hnext.
    - exact (supports_input γ heap policy table inputs stack w i v Hi).
    - change (effect_at (E := Id) (option_effect (inputs !! i)) w (Returned v) w). rewrite Hi. by intros.
  Qed.

  Lemma type_constant stack code w i x :
    constants table !! i = Some x ->
    expression_typed (ObjectValue x :: stack) code w ->
    expression_typed stack (LoadConstant i :: code) w.
  Proof.
    intros Hi Hnext. eapply type_known with (r := Returned (ObjectValue x)) (after := w);
      last exact Hnext.
    - exact (supports_constant γ heap policy table inputs stack w i x Hi).
    - change (effect_at (E := Id) (option_effect (ObjectValue <$> constants table !! i)) w
        (Returned (ObjectValue x)) w). rewrite Hi. by intros.
  Qed.

  Lemma type_name stack code w i x key :
    name_at (name_literals table) i = Some (x,key) ->
    expression_typed (ObjectValue x :: stack) code w ->
    expression_typed stack (LoadNameLiteral i :: code) w.
  Proof.
    intros Hi Hnext. have Hx := name_index _ _ _ _ Hi.
    eapply type_known with (r := Returned (ObjectValue x)) (after := w); last exact Hnext.
    - exact (supports_name γ heap policy table inputs stack w i x Hx).
    - change (effect_at (E := Id) (option_effect (ObjectValue <$> name_ids (name_literals table) !! i))
        w (Returned (ObjectValue x)) w). rewrite Hx. by intros.
  Qed.

  Lemma type_scalar stack code w z :
    expression_typed (ScalarValue z :: stack) code w ->
    expression_typed stack (LoadScalar z :: code) w.
  Proof.
    intros Hnext. eapply type_known with (r := Returned (ScalarValue z)) (after := w);
      last exact Hnext.
    - apply (supports_value _ _ _ _ _ (ScalarValue z)). by intros x Hx; apply not_elem_of_nil in Hx.
    - by intros.
  Qed.
End Typing.
