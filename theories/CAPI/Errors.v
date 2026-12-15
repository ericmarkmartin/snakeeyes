From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Errors.
From SnakeEyes.CAPI Require Import Unary Binary Status Reference CString Exception Binding Keyed.

Section Errors.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : error_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition raised_post (action : E -> W -> Prop) : iProp Σ :=
    (∃ e after, ⌜action e after⌝ ∗ runtime after (Some e))%I.

  Definition set_none_spec (api : loc) : iProp Σ :=
    (□ ∀ p cls w, ⌜class_valid (exceptions model) w cls⌝ -∗ receiver p cls -∗ runtime w None -∗
      WP call_ptr api p {{ _, receiver p cls ∗ raised_post (set_object model cls None w) }})%I.

  Definition set_object_spec (api : loc) : iProp Σ :=
    (□ ∀ p q cls value w, ⌜class_valid (exceptions model) w cls⌝ -∗
      receiver p cls -∗ live_argument receiver q value -∗ runtime w None -∗
      WP call_pair api p q {{ _, receiver p cls ∗ live_argument receiver q value ∗
        raised_post (set_object model cls value w) }})%I.

  Definition set_string_spec (api : loc) : iProp Σ :=
    (□ ∀ p q cls bytes w, ⌜class_valid (exceptions model) w cls⌝ -∗
      receiver p cls -∗ cstring q bytes -∗ runtime w None -∗
      WP call_pair api p q {{ _, receiver p cls ∗ cstring q bytes ∗
        raised_post (set_string model cls bytes w) }})%I.

  Definition builtin_return kind v :=
    match kind with
    | BadArgument => val_to_Z v i32 = Some 0
    | NoMemory => val_to_loc v = Some NULL_loc
    | BadInternalCall => True
    end.

  Definition builtin_spec kind (api : loc) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ WP Call (Val api) []
      {{ v, ⌜builtin_return kind v⌝ ∗ raised_post (set_builtin model kind w) }})%I.

  Variable view : exception_view W O E.

  (* ExceptionMatches requires a pending exception. Neither test consumes it. *)
  Definition matches_spec (api : loc) : iProp Σ :=
    (□ ∀ p target classes w e, ⌜targets view w target classes⌝ -∗
      receiver p target -∗ runtime w (Some e) -∗ WP call_ptr api p
      {{ v, receiver p target ∗
        ⌜val_to_Z v i32 = Some (bool_code (accepts view w (class_of view w e) classes))⌝ ∗
        runtime w (Some e) }})%I.

  Definition given_matches_spec (api : loc) : iProp Σ :=
    (□ ∀ p q obj cls target classes w err,
      ⌜given_class view w obj cls⌝ -∗ ⌜targets view w target classes⌝ -∗
      receiver p obj -∗ receiver q target -∗ runtime w err -∗ WP call_pair api p q
      {{ v, receiver p obj ∗ receiver q target ∗
        ⌜val_to_Z v i32 = Some (bool_code (accepts view w cls classes))⌝ ∗ runtime w err }})%I.

  Definition setter_entry api := projected_binding (key_expr api) (λ _, tt).
  Definition builtin_entry kind (api : loc) : binding Σ unit unit :=
    caesium_binding (λ _ : unit, Call (Val api) []) (λ v _, builtin_return kind v).
  Definition match_entry api :=
    caesium_binding (call_ptr api) (λ v b, val_to_Z v i32 = Some (bool_code b)).

  Lemma set_none_spec_equiv api :
    set_none_spec api ⊣⊢ Iris.Errors.set_none_spec model runtime receiver
      (projected_binding (call_ptr api) (λ _, tt)).
  Proof. done. Qed.

  Lemma set_object_spec_equiv api :
    set_object_spec api ⊣⊢ Iris.Errors.set_object_spec model runtime receiver
      (live_argument receiver) (setter_entry api).
  Proof. done. Qed.

  Lemma set_string_spec_equiv api :
    set_string_spec api ⊣⊢
    Iris.Errors.set_string_spec model runtime receiver cstring (setter_entry api).
  Proof. done. Qed.

  Lemma builtin_spec_equiv kind api :
    builtin_spec kind api ⊣⊢ Iris.Errors.builtin_spec model runtime kind (builtin_entry kind api).
  Proof.
    iSplit; iIntros "#H !>" (w) "Hw"; iApply (wp_wand with "(H Hw)"); iIntros (v) "Hpost".
    - by iExists tt.
    - by iDestruct "Hpost" as ([]) "[$ $]".
  Qed.

  Lemma matches_spec_equiv api :
    matches_spec api ⊣⊢ Iris.Errors.matches_spec runtime receiver view (match_entry api).
  Proof.
    iSplit; iIntros "#H !>" (p target classes w e Htarget) "Hp Hw";
      iPoseProof ("H" $! p target classes w e with "[//] Hp Hw") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (v) "Hpost".
    - iDestruct "Hpost" as "(Hp & %Hv & Hw)".
      iExists (accepts view w (class_of view w e) classes). by iFrame.
    - iDestruct "Hpost" as (b Hv) "($ & -> & $)". done.
  Qed.

  Lemma given_matches_spec_equiv api :
    given_matches_spec api ⊣⊢ Iris.Errors.given_matches_spec runtime receiver view
      (caesium_binding (key_expr api) (λ v b, val_to_Z v i32 = Some (bool_code b))).
  Proof.
    iSplit; iIntros "#H !>" (p q obj cls target classes w err Hcls Htarget) "Hp Hq Hw";
      iPoseProof ("H" $! p q obj cls target classes w err with "[//] [//] Hp Hq Hw") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (v) "Hpost".
    - iDestruct "Hpost" as "(Hp & Hq & %Hv & Hw)".
      iExists (accepts view w cls classes). by iFrame.
    - iDestruct "Hpost" as (b Hv) "($ & $ & -> & $)". done.
  Qed.

  Lemma wp_matches_member api p target classes w e :
    targets view w target classes ->
    class_valid view w (class_of view w e) -> In (class_of view w e) classes ->
    matches_spec api -∗ receiver p target -∗ runtime w (Some e) -∗
    WP call_ptr api p {{ v, receiver p target ∗ ⌜val_to_Z v i32 = Some 1⌝ ∗ runtime w (Some e) }}.
  Proof.
    intros Ht Hv Hin. rewrite matches_spec_equiv. iIntros "Hapi Hp Hw".
    iPoseProof (Iris.Errors.run_matches_member runtime receiver view (match_entry api)
      p target classes w e Ht Hv Hin with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (b Hz) "($ & -> & $)". done.
  Qed.
End Errors.

Section Composed.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : error_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Let view := exceptions model.

  Definition set_matches_post p q cls target w v : iProp Σ :=
    (receiver p cls ∗ receiver q target ∗ ∃ e after classes,
      ⌜set_object model cls None w e after⌝ ∗ ⌜targets view after target classes⌝ ∗
      ⌜val_to_Z v i32 = Some (bool_code (accepts view after (class_of view after e) classes))⌝ ∗
      runtime after (Some e))%I.

  Lemma wp_set_matches_calls set check p q cls target w :
    class_valid view w cls ->
    (∀ e after, set_object model cls None w e after -> ∃ classes, targets view after target classes) ->
    set_none_spec model runtime receiver set -∗ matches_spec runtime receiver view check -∗
    receiver p cls -∗ receiver q target -∗ runtime w None -∗
    WP call_ptr set p {{ _, WP call_ptr check q {{ set_matches_post p q cls target w }} }}.
  Proof.
    intros Hcls Ht. rewrite set_none_spec_equiv matches_spec_equiv.
    iIntros "Hset Hcheck Hp Hq Hw".
    iPoseProof (Iris.Errors.run_set_matches model runtime receiver
      (projected_binding (call_ptr set) (λ _, tt)) (match_entry check)
      p q cls target w Hcls Ht with "Hset Hcheck Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (b Hv) "($ & $ & H)". iDestruct "H" as (e after classes) "(%Hset & %Htargets & -> & Hw)".
    iExists e, after, classes. by iFrame.
  Qed.

  Variable owned : loc -> E -> iProp Σ.

  Definition captured_object p q cls x w :=
    Iris.Errors.captured runtime receiver (live_argument receiver)
      (set_object model) (exception_reference owned) p q cls x w.

  Lemma wp_capture_object_calls set take p q cls x w :
    class_valid view w cls ->
    set_object_spec model runtime receiver set -∗ get_raised_spec runtime owned take -∗
    receiver p cls -∗ live_argument receiver q x -∗ runtime w None -∗
    WP call_pair set p q {{ _, WP Call (Val take) [] {{ captured_object p q cls x w }} }}.
  Proof.
    intros Hcls. rewrite set_object_spec_equiv get_raised_spec_equiv.
    exact (Iris.Errors.run_set_capture model runtime receiver (live_argument receiver)
      (set_object model) (Iris.Reference.optional_owned pointer_value owned) (setter_entry set)
      (projected_binding (λ _ : unit, Call (Val take) []) id) p q cls x w Hcls).
  Qed.
End Composed.
