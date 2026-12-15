From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Errors ExceptionFields Reporting.
From SnakeEyes.Iris Require Import Contract Reporting.
From SnakeEyes.CAPI Require Import Unary Reference Exception Binding.

Section Reporting.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : report_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.
  Let ev := view (fields model).
  Let live := live_argument receiver.

  Definition display_entry (api : loc) : binding Σ (loc * loc * loc) unit :=
    projected_binding (λ p : loc * loc * loc, Call (Val api) [Val p.1.1; Val p.1.2; Val p.2])
      (λ _, tt).

  Definition display_api api := display_spec model runtime receiver live (display_entry api).

  Definition unary_entry (api : loc) : binding Σ loc unit :=
    projected_binding (call_ptr api) (λ _, tt).

  Definition exception_api api := exception_spec model runtime receiver (unary_entry api).

  Definition unraisable_api api := unraisable_spec model runtime live (unary_entry api).

  Definition print_api (api : loc) :=
    print_spec model runtime
      (projected_binding (λ _ : unit, Call (Val api) []) (λ _, tt)).

  Definition int_arg v n := val_to_Z v i32 = Some n.
  Definition print_entry (api : loc) : binding Σ val unit :=
    projected_binding (λ v : val, Call (Val api) [Val v]) (λ _, tt).

  Definition print_ex_api api := print_ex_spec model runtime int_arg (print_entry api).

  Lemma wp_silent api (unused : loc) p q e tb w :
    instance_of ev w (instance ev e) = Some e ->
    (forall out mid, lookup model Stderr w out mid ->
        out = Returned (Some (none_object ev)) /\ mid = w) ->
    (forall ready, release model (none_object ev) None w ready -> ready = w) ->
    display_api api -∗ receiver p (instance ev e) -∗ live q tb -∗ runtime w None -∗
    WP Call (Val api) [Val unused; Val p; Val q] {{ _,
      receiver p (instance ev e) ∗ live q tb ∗ runtime w None }}.
  Proof.
    iIntros (He Hstderr Hrelease) "Hapi Hp Hq Hw".
    iApply (run_silent model runtime receiver live (display_entry api)
      unused p q e tb w He Hstderr Hrelease with "Hapi Hp Hq Hw").
  Qed.

  Lemma wp_print_ex_returning api v n w e :
    int_arg v n -> exits model w e = false ->
    (forall secondary, ~ hook_exit model (snapshot model w e) secondary) ->
    print_ex_api api -∗ runtime w (Some e) -∗
    WP Call (Val api) [Val v] {{ _, printed model runtime (last_vars n) w e }}.
  Proof.
    iIntros (Hv Hexit Hhook) "Hapi Hw".
    iApply (run_print_ex model runtime int_arg (print_entry api) v n w e
      Hv Hexit Hhook with "Hapi Hw").
  Qed.

  (* The postcondition uses only an empty optional reference. The
     binding can therefore require no particular exception ownership
     predicate of the caller after the second call. *)
  Definition confirmed p obj w e v : iProp Σ :=
    (⌜val_to_loc v = Some NULL_loc⌝ ∗ reported model runtime live p obj w e)%I.

  Lemma wp_confirm_start api take p obj w e :
    unraisable_api api -∗ get_raised_spec runtime exception_ref take -∗
    live p obj -∗ runtime w (Some e) -∗
    WP call_ptr api p {{ _, WP Call (Val take) [] {{ confirmed p obj w e }} }}.
  Proof.
    iIntros "Hapi Htake Hp Hw". iEval (rewrite get_raised_spec_equiv) in "Htake".
    iApply (run_confirm model runtime live
      (Iris.Reference.optional_owned pointer_value exception_ref) (unary_entry api)
      (projected_binding (λ _ : unit, Call (Val take) []) id) p obj w e
      with "Hapi Htake Hp Hw").
  Qed.
End Reporting.
