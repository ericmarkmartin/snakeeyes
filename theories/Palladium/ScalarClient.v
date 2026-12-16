From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length.
From SnakeEyes.Iris Require Import Ownership Publication Size.
From SnakeEyes.Palladium Require Import Language Binding Resources Typing WorldEvidence
  Expression ExpressionEffects ScalarClosure ScalarObservation.

Section Read.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable Γ : W -> environment Σ W Id.
  Hypothesis scope : ∀ v w, names (Γ v) = names (Γ w).
  Hypothesis facts : ∀ v w, evidence (Γ v) w ⊣⊢ ⌜w = v⌝.
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation size := (size_action m).
  Local Notation check := (typed_regs m γ δ heap extra).
  Hypothesis Hsize : ⊢ generic_size_spec (maximum m) (lookup_length m) (missing_length m)
    (invoke_length m) (physical δ runtime) (logical_handle (root γ)) (length_entry m δ).

  (* A postcondition about the visible scalar suffices. The proof
     neither compares range witnesses nor assumes a stable lookup. *)
  Lemma type_observed_length i x w (r : outcome Id) t zs rest Q :
    names (Γ w) !! i = Some x ->
    effect_at (observed_scalar (size x)) w (tagged_exit ScalarValue r) t ->
    (match r with
     | Returned n => check (Γ t) (n :: zs) rest Q
     | Raised e => ⊢ Q t (Raised e)
     end) ->
    check (Γ w) zs (BindLength i rest) Q.
  Proof.
    intros Hlookup Hmeasured Hnext.
    destruct (proj1 (observed_scalar_iff _ _ _ _) Hmeasured) as [_ Hall].
    eapply TyBindLength with (x:=x) (D:=λ _, Γ t) (P:=λ n, r = Returned n).
    - exact Hlookup.
    - eapply typed_by_contract with (P:=λ actual, actual = w).
      + exact Hsize.
      + intros actual. rewrite facts. by iIntros "_ $".
      + iIntros (actual out after -> Hrun) "_".
        destruct (Hall _ _ Hrun) as [Heq ->]. destruct out as [n|e], r as [z|err];
          try discriminate; injection Heq as <-.
        * rewrite /bind_post facts. done.
        * by iApply Hnext.
    - intros. apply scope.
    - intros n ->. done.
  Qed.
End Read.

Definition repeated_read {F} (keep_first : bool) : code F :=
  Copy 0 (BindLength 0 (BindLength 1 (ReturnScalar (if keep_first then 1 else 0)))).

Definition repeated_answer {Id} (keep_first : bool) (first second : outcome Id) :=
  match first, second with
  | Raised e, _ | _, Raised e => Raised e
  | Returned a, Returned b => Returned (if keep_first then a else b)
  end.

Definition repeated_world {W Id} (first : outcome Id) (t u : W) :=
  match first with Raised _ => t | Returned _ => u end.

Section Twice.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable x : Id.
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation read := (observed_scalar (size_action m x)).
  Local Notation aliases w := ((x,unknown) :: known_world (Σ:=Σ) x w).

  (* Read through two aliases. The second observation is required
     only on success and is made in the world left by the first. *)
  Theorem type_repeated_read keep w (first second : outcome Id) t u :
    (⊢ generic_size_spec (maximum m) (lookup_length m) (missing_length m)
      (invoke_length m) (physical δ runtime) (logical_handle (root γ)) (length_entry m δ)) ->
    effect_at read w (tagged_exit ScalarValue first) t ->
    (∀ n, first = Returned n -> effect_at read t (tagged_exit ScalarValue second) u) ->
    typed m γ δ heap extra (known_world x w) (repeated_read keep)
      (world_result (repeated_world first t u) (repeated_answer keep first second)).
  Proof.
    intros Hsize Hfirst Hsecond.
    have Hfacts : ∀ v a : W, evidence (aliases v) a ⊣⊢ ⌜a = v⌝.
    { intros. by rewrite /evidence big_sepL_cons /unknown left_id big_sepL_singleton. }
    have Hread := type_observed_length m γ δ heap extra (λ v : W, aliases v)
      (λ _ _, eq_refl) Hfacts Hsize.
    eapply TyCopy with (x:=x); first done.
    eapply Hread; [done|exact Hfirst|].
    destruct first as [n|e]; last by iPureIntro.
    eapply Hread; [done|exact (Hsecond n eq_refl)|].
    destruct second as [z|e]; last by iPureIntro.
    eapply TyReturnScalar with (z:=if keep then n else z); first by destruct keep.
    intros after. rewrite Hfacts. by iIntros "->".
  Qed.
End Twice.
