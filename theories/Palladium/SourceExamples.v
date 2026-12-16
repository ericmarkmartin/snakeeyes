From Stdlib Require Import String ZArith ssreflect.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup HookOverride
  Metadata CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionLower
  ExpressionFrame ExpressionHook SavedGlobalModel SavedGlobalProgram RelayBinding
  SourceSlots SourceExpression.
Require SnakeEyes.Palladium.ExpressionRebinding.

Local Open Scope string_scope.

(* No literal indexes in these forms. Only the emitted expression
   contains slots, and lower_return still checks the local scope. *)
Definition named_field :=
  Expr.Return <$> Source.Field field_names (Expr.Local "obj") (Metadata.ascii "field") None.

Example checked_field :
  named_field = Some field_program ∧
  named_field ≫= lower_return (frame_layout field_names field_locals) = Some field_code.
Proof. by split. Qed.

Theorem named_field_run model w out after :
  effect_at (get model Attribute 2 6) w out after ->
  ∃ code, named_field ≫= lower_return (frame_layout field_names field_locals) = Some code ∧
    adequate (Λ:=expression_machine (field_api model) field_names field_locals.*2)
      NotStuck (Evaluating [] code) (w,None)
      (λ r σ, r = field_result out ∧ σ = (after,pending r)) ∧
    ∃ n, nsteps (Λ:=expression_machine (field_api model) field_names field_locals.*2) n
      ([Evaluating [] code],(w,None)) []
      ([Complete (field_result out)],(after,pending (field_result out))).
Proof.
  intros H. exists field_code. split; first done.
  destruct (field_observed model w out after H) as [[Hdone Hsteps] Hrun].
  split; last done. constructor; last done.
  intros rest σ r Hr. by destruct (Hdone rest σ r Hr) as [-> ->].
Qed.

Definition ambiguous : pools nat := Pools [] [(6,field_key);(9,field_key)].
Definition repeated : pools nat := Pools [] [(6,field_key);(6,field_key)].

Example ambiguous_rejected :
  Source.Field ambiguous (Expr.Local "obj") field_key None = None.
Proof. reflexivity. Qed.

Example identity_selects_second :
  Source.Field ambiguous (Expr.Local "obj") field_key (Some 9) =
    Some (Expr.GetAttr (Expr.Local "obj") (Expr.NameLiteral 1)).
Proof. reflexivity. Qed.

Example identity_without_spelling_rejected :
  Source.Field ambiguous (Expr.Local "obj") (Metadata.ascii "other") (Some 9) = None.
Proof. reflexivity. Qed.

Example shared_identity_accepted : literal_slot repeated field_key None = Some 0.
Proof. reflexivity. Qed.

Example unicode_operand :
  Source.Field (Pools [] [(6,[955%Z])]) (Expr.Local "obj") [955%Z] None =
    Some (Expr.GetAttr (Expr.Local "obj") (Expr.NameLiteral 0)).
Proof. reflexivity. Qed.

(* Resolve the two code tables for the reentrant Relay example. The
   captured values use object identities. target is a runtime lookup. *)
Definition assemble_relay (key : relay_frame) : option (expression_body string nat) :=
  match key with
  | RelayOuter =>
      target ← Source.Global target_table target_key None;
      Some (Body 9 ["thunk"] target_table
        (Expr.Return (Expr.Call target [Expr.Local "thunk"])))
  | RelayThunk =>
      echo ← Source.Constant relay_table 8;
      receiver ← Source.Constant relay_table 2;
      trigger ← Source.Field relay_table receiver trigger_key None;
      Some (Body 4 [] relay_table (Expr.Return (Expr.Call echo [trigger])))
  end.

Lemma relay_assembled key : assemble_relay key = Some (relay_bodies key).
Proof. by destruct key. Qed.

Section Len.
  Import ExpressionRebinding.
  Local Instance identity_dec : EqDecision identity.
  Proof. solve_decision. Defined.

  Definition named_len : option (Expr.statement string) :=
    f ← Source.Global table (Metadata.ascii "len") None;
    Some (Expr.Return (Expr.Call f [argument])).

  (* Name resolution never silently selects the optimized code. *)
  Example named_len_dispatch :
    named_len = Some program ∧
    named_len ≫= lower_return (frame_layout table locals) = Some code ∧
    code ≠ fast.
  Proof. split; first done. split; [done|discriminate]. Qed.
End Len.
