From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionLower
  ExpressionOwnership FrameOpenTyping FrameExpression.

Section Operations.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation typed := (frame_typed api table locals.*2 γ heap policy).
  Local Notation checked := (open_expression api table locals γ heap policy).
  Local Notation action := (open_operation table locals γ heap policy).
  Local Notation step := (open_instruction api table locals γ heap policy).
  Implicit Types (stack : list (datum Id)) (w : W) (k : datum Id -> W -> Prop)
    (fail : Id -> W -> Prop).

  Lemma open_determined op stack w k fail out after :
    (⊢ supports_expression γ heap policy (active_roots table locals.*2 stack) w op) ->
    effect_at op w out after ->
    match out with Returned v => k v after | Raised e => fail e after end ->
    action op stack w k fail.
  Proof.
    intros Hsupport Hop Hnext. split; first done. split.
    - intros v mid Hrun. by apply Hop in Hrun as [<- <-].
    - intros e mid Hrun. by apply Hop in Hrun as [<- <-].
  Qed.

  Lemma open_constant i stack w k fail x :
    constants table !! i = Some x ->
    k (ObjectValue x) w ->
    checked (Expr.Constant i) stack w k fail.
  Proof.
    intros Hi Hnext code suffix post Hcode Hgood Hbad. cbn [emit_expression] in Hcode.
    destruct (Nat.ltb _ _) eqn:Hok; last discriminate. injection Hcode as <-.
    apply (step (LoadConstant i) [] stack w k fail); try done.
    eapply open_determined with (out := Returned (ObjectValue x)) (after := w); last done.
    - exact (supports_constant γ heap policy table locals.*2 stack w i x Hi).
    - cbn [perform]. rewrite Hi. by intros.
  Qed.

  Lemma open_literal i stack w k fail x key :
    name_at (name_literals table) i = Some (x,key) ->
    k (ObjectValue x) w ->
    checked (Expr.NameLiteral i) stack w k fail.
  Proof.
    intros Hi Hnext code suffix post Hcode Hgood Hbad. cbn [emit_expression] in Hcode.
    destruct (Nat.ltb _ _) eqn:Hok; last discriminate. injection Hcode as <-.
    apply (step (LoadNameLiteral i) [] stack w k fail); try done.
    have Hname := name_index _ _ _ _ Hi.
    eapply open_determined with (out := Returned (ObjectValue x)) (after := w); last done.
    - exact (supports_name γ heap policy table locals.*2 stack w i x Hname).
    - cbn [perform]. rewrite Hname. by intros.
  Qed.

  (* The literal is fixed. Its interpretation in a module and its
     builtins must be justified at the actual time of resolution. *)
  Lemma open_global i stack w k fail x key :
    name_at (name_literals table) i = Some (x,key) ->
    action (global_effect api (ObjectValue x)) (ObjectValue x :: stack) w k fail ->
    checked (Expr.Global i) stack w k fail.
  Proof.
    intros Hi Hresolve code suffix post Hcode Hgood Hbad. cbn [emit_expression] in Hcode.
    destruct (Nat.ltb _ _) eqn:Hok; last discriminate. injection Hcode as <-.
    apply (open_literal i stack w (λ v mid, action (global_effect api v) (v :: stack)
      mid k fail) fail x key Hi Hresolve [LoadNameLiteral i] (ResolveGlobal :: suffix)).
    - cbn [emit_expression]. by rewrite Hok.
    - intros v mid Hread. by apply (step ResolveGlobal [v] stack mid k fail).
    - done.
  Qed.

  Lemma open_attribute x name stack w k fail :
    checked x stack w (λ receiver mid, checked name (receiver :: stack) mid
      (λ key after, action (attribute_effect api receiver key) (key :: receiver :: stack)
        after k fail) fail) fail ->
    checked (Expr.GetAttr x name) stack w k fail.
  Proof.
    intros Hx code suffix post Hcode Hgood Hbad.
    apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
    apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
    rewrite -!app_assoc. apply Hx; [done| |done].
    intros v mid Hname. apply Hname; [done| |done].
    intros key next Hread. by apply (step LookupAttribute [v;key] stack next k fail).
  Qed.

  Lemma open_scalar z stack w k fail :
    k (ScalarValue z) w -> checked (Expr.Scalar z) stack w k fail.
  Proof.
    intros Hnext code suffix post [= <-] Hgood Hbad.
    apply (step (LoadScalar z) [] stack w k fail); try done.
    eapply open_determined with (out := Returned (ScalarValue z)) (after := w); last done.
    - apply (supports_value _ _ _ _ _ (ScalarValue z)). by intros x Hx; apply not_elem_of_nil in Hx.
    - by intros.
  Qed.

  Lemma open_measure x stack w k fail :
    checked x stack w (λ v mid, action (measure_effect api v) (v :: stack) mid k fail) fail ->
    checked (Expr.RawLength x) stack w k fail.
  Proof.
    intros Hx code suffix post Hcode Hgood Hbad.
    apply join_code_result in Hcode as (a & b & Ha & [= <-] & ->).
    rewrite -app_assoc. apply Hx; [done| |done].
    intros v mid Hread. by apply (step MeasureLength [v] stack mid k fail).
  Qed.

  Lemma open_box x stack w k fail :
    checked x stack w (λ v mid, action (wrap_effect api v) (v :: stack) mid k fail) fail ->
    checked (Expr.BoxInteger x) stack w k fail.
  Proof.
    intros Hx code suffix post Hcode Hgood Hbad.
    apply join_code_result in Hcode as (a & b & Ha & [= <-] & ->).
    rewrite -app_assoc. apply Hx; [done| |done].
    intros v mid Hread. by apply (step MakeInteger [v] stack mid k fail).
  Qed.
End Operations.
