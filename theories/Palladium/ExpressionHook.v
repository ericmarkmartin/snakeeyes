From Stdlib Require Import String ZArith ssreflect.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Metadata CodeNames
  Methods MethodArithmetic Lookup ExceptionFilter AttributeHook HookOverride.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionMachine
  ExpressionLower ExpressionRuns ExpressionEffects ExpressionFields.

Local Open Scope string_scope.

(* Object 6 is the code object's literal "field". The instance method
   receives this very object. Its text is a fact of the runtime model. *)
Definition field_key := Metadata.ascii "field".
Definition field_names : pools nat := Pools [] [(6,field_key)].
Definition field_strings : text_model hook_world nat unit := {|
  payload := λ _ x, if Nat.eqb x 6 then Some field_key else None;
  exact_string := λ _ x, Nat.eqb x 6;
  utf8_cache := λ _ _, None;
  utf8_cache_plain := ltac:(intros; discriminate);
  make_text := λ _ _ _ _, False;
  fail_text := λ _ _ _ _, False;
  xid_start := λ _, false;
  xid_continue := λ _, false
|}.

Lemma field_valid w : names_valid field_strings w (name_literals field_names).
Proof.
  constructor; last constructor. split; first done.
  unfold valid_text, codepoint. cbn. repeat constructor; done.
Qed.

Example field_literal w :
  6 ∈ pool_roots field_names ∧ valid_text field_key ∧
  Text.payload field_strings w 6 = Some field_key.
Proof. exact (field_spelling field_strings field_names w 0 6 field_key (field_valid w) eq_refl). Qed.

Definition field_locals := [("obj", ObjectValue 2)].
Definition field_program := Expr.Return (Expr.GetAttr (Expr.Local "obj") (Expr.NameLiteral 0)).
Definition field_code := [ReadLocal 0; LoadNameLiteral 0; LookupAttribute].

Example compile_field :
  lower_return (frame_layout field_names field_locals) field_program = Some field_code.
Proof. reflexivity. Qed.

Example absent_local_rejected :
  lower_return (Layout ["obj"] 0 1) (return_field "other" 0) = None.
Proof. reflexivity. Qed.

Example absent_literal_rejected :
  lower_return (Layout ["obj"] 0 1) (return_field "obj" 1) = None.
Proof. reflexivity. Qed.

(* Object 7 is the reserved exception identity. Only the attribute
   operation is needed by this program. *)
Definition field_api (model : lookup_model hook_world nat unit) :=
  ExpressionRuntime (λ _, impossible_effect) (dynamic_attribute model (λ _, 7))
    (λ _ _, impossible_effect) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).

(* A second profile classifies the primary exception as unrelated
   to AttributeError. It must bypass descriptor binding and still
   release the saved hook after the reentrant class change. *)
Definition propagate_base : lookup_model hook_world nat unit := {|
  get := get plain_hooks;
  direct_lookup := direct_lookup plain_hooks;
  is_missing := λ _ _, false;
  clear_missing := clear_missing plain_hooks;
  discard_value := discard_value plain_hooks;
  report := report plain_hooks
|}.
Definition propagate_lookup := hook_lookups switching_hooks propagate_base (λ _ x, Nat.eqb x 2).
Definition hook_uncaught := hook_release (hook_primary_phase hook_start) 3 (Some tt).
Definition hook_failed := hook_release hook_uncaught 4 (Some tt).

Lemma field_failure :
  effect_at (get propagate_lookup Attribute 2 6) hook_start (Raised tt) hook_failed.
Proof.
  apply (fallback_skipped_error switching_hooks propagate_base 4 2 6 hook_start tt
    hook_uncaught hook_failed); [done| |by intros].
  have Herr : effect_at
    (optional_result (cleanup (release_hook switching_hooks) 3
      (selected_call switching_methods [6] 3 2))) hook_start (Raised tt) hook_uncaught.
  { apply chain_error_at. eapply (cleanup_at _ _ _ _ _ (hook_primary_phase hook_start)).
    - intros out after. rewrite (direct_call switching_methods [6] 3 2 hook_start out after
        (Target 3 (Some 2)) eq_refl).
      eapply (cleanup_at _ _ _ _ _ (hook_invoke hook_start 3 [2;6])); by intros.
    - by intros. }
  intros out after.
  rewrite (primary_custom switching_hooks propagate_base 2 6 hook_start 3 eq_refl eq_refl).
  rewrite /custom_primary /catch_missing.
  by rewrite (filter_at _ _ _ _ _ _ _ _ Herr).
Qed.

Definition field_result out := tagged_exit ObjectValue (name_exception (λ _ : unit, 7) out).

Section Trace.
  Variable model : lookup_model hook_world nat unit.
  Variable w : hook_world.
  Variable out : api_result nat unit.
  Variable after : hook_world.
  Hypothesis known : effect_at (get model Attribute 2 6) w out after.
  Local Notation api := (field_api model).
  Local Notation lang := (expression_machine api field_names field_locals.*2).
  Local Notation result := (field_result out).

  Theorem field_source mode post :
    evaluate_return api field_names field_locals mode field_program w post <-> post result after.
  Proof.
    exact (field_exact api field_names field_locals "obj" 2 eq_refl 0 6 field_key
      mode w _ after post eq_refl (dynamic_attribute_at model (λ _,7) 2 6 w out after known)).
  Qed.

  Definition field_observation :=
    adequate (Λ := lang) NotStuck (Evaluating [] field_code) (w,None)
      (λ r σ, r = result ∧ σ = (after,pending result)) ∧
    ∃ k, nsteps (Λ := lang) k ([Evaluating [] field_code],(w,None)) []
      ([Complete result],(after,pending result)).

  Theorem field_observed : field_observation.
  Proof.
    split.
    - apply (proj1 (lower_return_safe api field_names field_locals _ _ compile_field w _)).
      by apply field_source.
    - apply (proj1 (lower_return_possible api field_names field_locals _ _ compile_field w _ _)).
      by apply field_source.
  Qed.
End Trace.

(* The first read returns the name. The same code in the changed
   world returns the receiver. A non-missing error escapes with the
   mutation committed and the pending indicator set to object 7. *)
Example saved_descriptor_returns_name :
  field_observation switching_lookup hook_start (Returned 6) hook_first.
Proof. by apply field_observed, first_hook. Qed.

Example reread_returns_self :
  field_observation switching_lookup hook_first (Returned 2) hook_second.
Proof. by apply field_observed, second_hook. Qed.

Example failed_read_keeps_mutation :
  field_observation propagate_lookup hook_start (Raised tt) hook_failed.
Proof. by apply field_observed, field_failure. Qed.
