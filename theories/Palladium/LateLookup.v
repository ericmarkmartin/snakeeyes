From Stdlib Require Import String ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Attributes GlobalLookup.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionIdentity
  SavedGlobalModel SavedGlobalProgram.

Local Open Scope string_scope.

(* An observable global lookup, for example through a custom mapping.
   Even a failed read increments the counter. The receiver's descriptor
   changes the namespace in the first component of the world. *)
Definition lookup_world := (binding_state * nat)%type.
Definition count_read (allowed : bool) name : effect lookup_world (option nat) nat :=
  λ w r after, after.2 = S w.2 ∧ if allowed
    then read_namespace name w.1 r after.1
    else r = Raised 7 ∧ after.1 = w.1.
Definition logged_name allowed :=
  resolve_name (count_read allowed) (λ _, succeed None)
    (λ _ w err after, err = 7 ∧ after = w).
Definition lookup_reply (allowed : bool) phase : api_result nat nat :=
  if allowed then Returned (selected_target phase) else Raised 7.

Lemma logged_at allowed phase n :
  effect_at (logged_name allowed 12) (phase,n) (lookup_reply allowed phase) (phase,S n).
Proof.
  destruct allowed.
  - apply global_value. intros out [u m]. simpl. unfold count_read, read_namespace.
    change (m = S n ∧ succeed (field_at (binding_heap phase) 11 target_key) phase out u <->
      out = Returned (Some (selected_target phase)) ∧ (u,m) = (phase,S n)).
    rewrite /field_at /binding_heap lookup_insert_eq /global_namespace /put_attribute /=
      lookup_insert_eq /succeed. naive_solver.
  - apply lookup_error_at. intros out [u m]. unfold count_read. simpl. naive_solver.
Qed.

Lemma read_cannot_disappear allowed phase n x :
  ¬ effect_at (logged_name allowed 12) (phase,n) (Returned x) (phase,n).
Proof.
  intros H. have Hr : logged_name allowed 12 (phase,n) (Returned x) (phase,n) by apply H.
  apply logged_at in Hr as [_ [= Heq]]. lia.
Qed.

Definition logged_field x name : effect lookup_world nat nat :=
  λ w r after, generic_get switch_attributes x name w.1 r after.1 ∧ after.2 = w.2.

Lemma logged_trigger phase n :
  effect_at (logged_field 2 13) (phase,n) (switch_answer phase) (EchoInstalled,n).
Proof.
  intros r [u m]. unfold logged_field. cbn [fst snd]. rewrite trigger_at. naive_solver.
Qed.

Definition logged_api allowed :=
  ExpressionRuntime (logged_name allowed) logged_field (λ _ _, impossible_effect)
    1000%Z (λ _, impossible_effect) (λ _, impossible_effect).

(* def run(switch, x): return target(switch(x))
   def switch(x): return x.trigger
   def identity(x): return x *)
Inductive lookup_frame := RunLogged | SwitchLogged | IdentityLogged.
Definition logged_args := [3;2].
Definition logged_bodies key :=
  match key with
  | RunLogged => Body 9 ["switch";"x"] target_table
      (Expr.Return (Expr.Call (Expr.Global 0) [switch_call]))
  | SwitchLogged => global_bodies Switch
  | IdentityLogged => identity_body 6
  end.
