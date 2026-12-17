From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Text Attributes
  Lookup BuiltinGetattr.
From SnakeEyes.Palladium Require Import Expression FrameSteps GetattrGuard
  SavedGlobalModel SavedGlobalProgram.

(* Use the same module and name objects as SavedGlobal, with different
   callable behavior. Object 5 is getattr. Its auxiliary edge retains
   the TypeError instance 6. The descriptor can raise AttributeError 7.
   After the descriptor updates the module, 8 shadows the builtin. *)
Module AttrSite.
  Definition type_error (_ : list nat) (w : binding_state) (e : nat) t :=
    e = 6 ∧ t = w.
  Definition checked_get (kind : lookup_kind) x name w :=
    match kind with
    | Attribute =>
        match payload binding_strings w name with
        | Some _ => generic_get switch_attributes x name w
        | None => reject (type_error [x;name]) w
        end
    | Item => λ _ _, False
    end.
  Definition model : lookup_model binding_state nat nat := {|
    get := checked_get;
    direct_lookup := λ _ _ _, None;
    is_missing := λ kind e, match kind with Attribute => Nat.eqb e 7 | Item => false end;
    clear_missing := λ _ w t, t = w;
    discard_value := λ _ w t, t = w;
    report := λ _ w t, t = w
  |}.

  (* fetch() first triggers the descriptor, then returns either its
     name or a non-string receiver. The name may therefore arrive
     after the callee has disappeared from the module. *)
  Definition name (valid : bool) := if valid then 13 else 2.
  Definition fetch valid := chain (generic_get switch_attributes 2 13)
    (λ _, succeed (name valid)).
  Definition known (_ : binding_state) f := Nat.eqb f 5.
  Definition invoke valid (f : nat) xs :=
    match f,xs with
    | 3, [] => fetch valid
    | 5, _ => builtin_getattr model type_error xs
    | 8, [_;n] => succeed n
    | _, _ => reject (type_error xs)
    end.
  Definition api valid := replace_calls binding_api (invoke valid).
  Definition fast valid := Getattr.specialize binding_strings known (api valid).
  Definition guard := Getattr.candidate binding_strings known.

  Lemma identifies valid :
    Getattr.evidence binding_strings known (api valid) model type_error.
  Proof.
    split.
    - intros w f Hf. apply Nat.eqb_eq in Hf. by subst f.
    - intros w x n key Hkey out t.
      change (checked_get Attribute x n w out t <-> generic_get switch_attributes x n w out t).
      by rewrite /checked_get Hkey.
  Qed.

  Lemma agrees valid f xs w r t :
    call_object (fast valid) f xs w r t <-> call_object (api valid) f xs w r t.
  Proof. exact (Getattr.same_call _ _ _ _ _ _ _ _ _ _ (identifies valid)). Qed.

  Definition obtained valid w :=
    match w with PickAndRaise => Raised 7 | _ => Returned (name valid) end.
  Lemma fetch_at valid w :
    effect_at (fetch valid) w (obtained valid w) EchoInstalled.
  Proof.
    have H := trigger_at w. unfold fetch. destruct w.
    - eapply chain_success_at; first exact H. by intros.
    - by apply chain_error_at.
    - eapply chain_success_at; first exact H. by intros.
  Qed.

  Lemma malformed args w : effect_at (A:=nat) (reject (type_error args)) w (Raised 6) w.
  Proof.
    intros r t. split; first by intros (e & -> & -> & ->).
    by intros [-> ->]; exists 6.
  Qed.

  Definition reply (valid : bool) w : api_result nat nat :=
    match w with
    | PickInstalled => if valid then Returned 2 else Raised 6
    | PickAndRaise => Raised 7
    | EchoInstalled => Returned (name valid)
    end.

  Lemma invoke_at valid w :
    w ≠ PickAndRaise ->
    effect_at (invoke valid (selected_target w) [2;name valid])
      EchoInstalled (reply valid w) EchoInstalled.
  Proof.
    intros H. destruct w; last by intros.
    - destruct valid; first exact (trigger_at EchoInstalled).
      exact (malformed [2;2] EchoInstalled).
    - done.
  Qed.

  Example fresh_after_rebinding :
    guard (selected_target PickInstalled) [2;13] EchoInstalled = Some (2,13) ∧
    guard (selected_target EchoInstalled) [2;13] EchoInstalled = None ∧
    guard (selected_target PickInstalled) [2;2] EchoInstalled = None.
  Proof. done. Qed.
End AttrSite.
