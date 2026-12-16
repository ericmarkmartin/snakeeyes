From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Named Lowering Expression ExpressionMachine
  ExpressionLower ExpressionOwnership FrameOpenTyping.

(* Source-level expression rule. The caller chooses the success and
   exception refinements. The proof must work for any remaining code
   that can use the result. The stack contains earlier temporaries,
   such as a callee and all arguments already evaluated. *)
Section Expression.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation typed := (frame_typed api table locals.*2 γ heap policy).
  Local Notation emit := (emit_expression (frame_layout table locals)).
  Implicit Types (e : Expr.expression Name) (stack : list (datum Id)) (w : W)
    (k : datum Id -> W -> Prop) (fail : Id -> W -> Prop).

  (* Lowering is checked separately. In particular a proof about a
     missing name alone cannot justify entering a malformed frame. *)
  Definition open_expression e stack w k fail :=
    ∀ code suffix post, emit e = Some code ->
      (∀ v after, k v after -> typed post (v :: stack) suffix after) ->
      (∀ err after, fail err after -> post (Raised err) after) ->
      typed post stack (code ++ suffix) w.

  Lemma open_return e code w post :
    emit e = Some code ->
    open_expression e [] w (λ v, post (Returned v)) (λ err, post (Raised err)) ->
    typed post [] code w.
  Proof.
    intros Hcode Hexpr. rewrite -(app_nil_r code). apply Hexpr; first done.
    - intros v after Hv. by constructor.
    - done.
  Qed.

  Lemma open_weaken e stack w k k' fail fail' :
    open_expression e stack w k fail ->
    (∀ v after, k v after -> k' v after) ->
    (∀ err after, fail err after -> fail' err after) ->
    open_expression e stack w k' fail'.
  Proof.
    intros He Hv Herr code suffix post Hcode Hgood Hbad. apply He; first done.
    - intros v after Hstep. by apply Hgood, Hv.
    - intros err after Hstep. by apply Hbad, Herr.
  Qed.

  Lemma open_local name stack w k fail v :
    fetch name locals = Some v ->
    k v w ->
    open_expression (Expr.Local name) stack w k fail.
  Proof.
    intros Hname Hv code suffix post Hcode Hgood Hbad.
    apply fmap_Some in Hcode as (i & Hi & ->).
    rewrite (resolve_fetch name locals i Hi) in Hname.
    eapply frame_local; first exact Hname. by apply Hgood.
  Qed.

  (* Expose a single runtime action under precisely its operand
     roots. Both successful and exceptional successors matter. *)
  Definition open_operation (action : effect W (datum Id) Id) stack w k fail :=
    (⊢ supports_expression γ heap policy (active_roots table locals.*2 stack) w action) ∧
    (∀ v after, action w (Returned v) after -> k v after) ∧
    (∀ err after, action w (Raised err) after -> fail err after).

  Lemma open_instruction op args stack w k fail suffix post :
    arity op = length args ->
    open_operation (perform api table locals.*2 op args) (rev args ++ stack) w k fail ->
    (∀ v after, k v after -> typed post (v :: stack) suffix after) ->
    (∀ err after, fail err after -> post (Raised err) after) ->
    typed post (rev args ++ stack) (op :: suffix) w.
  Proof.
    intros Hlen (Hsupport & Hvalue & Herror) Hgood Hbad.
    destruct (instruction_inputs api table locals.*2 op args stack Hlen) as [Hop Hdrop].
    constructor.
    - left. by rewrite Hop.
    - rewrite Hop Hdrop. intros v after Hv. by apply Hgood, Hvalue.
    - rewrite Hop. intros err after He. by apply Hbad, Herror.
  Qed.
End Expression.
