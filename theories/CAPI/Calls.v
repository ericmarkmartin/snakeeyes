From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Reference Status.

Inductive compare_api := Rich | RichBool | UnicodeRich.

Section Calls.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : call_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition bool_post (action : api_result bool E -> W -> Prop) v : iProp Σ :=
    (∃ out after, ⌜action out after⌝ ∗ int_result runtime bool_code out after v)%I.

  Definition noargs_spec (api : loc) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ WP call_ptr api p
      {{ v, receiver p x ∗ object_post runtime owned_ref (apply_call model x None None w) v }})%I.

  Lemma wp_known_callback api p x w route value final :
    dispatch model w x = route ->
    (forall out after, invoke model route x None None w out after ->
      out = Returned value /\ after = final) ->
    noargs_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗ optional_ref owned_ref (Some value) v ∗ runtime final None }}.
  Proof.
    iIntros (Hroute Hknown) "#Hapi Hp Hw".
    iApply (wp_wand with "(Hapi Hp Hw)"). iIntros (v) "[Hp Hpost]".
    iDestruct "Hpost" as (out after Hcall) "Hresult".
    destruct Hcall as [Hinvoke _]. rewrite Hroute in Hinvoke.
    destruct (Hknown _ _ Hinvoke) as [-> ->]. by iFrame.
  Qed.

  Definition args_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x args w, ⌜optional_input (tuple_args model w) args⌝ -∗
      receiver p x -∗ live_argument receiver q args -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ live_argument receiver q args ∗
        object_post runtime owned_ref (apply_call model x args None w) v }})%I.

  Definition kwargs_spec (api : loc) : iProp Σ :=
    (□ ∀ p q r x args kwargs w, ⌜tuple_args model w args⌝ -∗
      ⌜optional_input (dict_args model w) kwargs⌝ -∗ receiver p x -∗ receiver q args -∗
      live_argument receiver r kwargs -∗ runtime w None -∗
      WP call_three api p (val_of_loc q) r {{ v, receiver p x ∗ receiver q args ∗
        live_argument receiver r kwargs ∗ object_post runtime owned_ref (apply_call model x (Some args) kwargs w) v }})%I.

  Definition type_spec (api : loc) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ WP call_ptr api p {{ v, receiver p x ∗
      ⌜is_type model w (actual_type model w x)⌝ ∗
      optional_ref owned_ref (Some (actual_type model w x)) v ∗ runtime w None }})%I.

  Definition test_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p q x cls w, receiver p x -∗ receiver q cls -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ receiver q cls ∗
        bool_post (test_type model kind x cls w) v }})%I.

  Definition subtype_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x y w, ⌜is_type model w x⌝ -∗ ⌜is_type model w y⌝ -∗
      receiver p x -∗ receiver q y -∗ runtime w None -∗ WP call_pair api p q
      {{ v, receiver p x ∗ receiver q y ∗ ⌜val_to_Z v i32 = Some (bool_code (subtype model w x y))⌝ ∗
        runtime w None }})%I.

  Definition flags_spec (api : loc) : iProp Σ :=
    (□ ∀ p x w, ⌜is_type model w x⌝ -∗ receiver p x -∗ runtime w None -∗ WP call_ptr api p
      {{ v, receiver p x ∗ ⌜val_to_Z v u64 = Some (flags model w x)⌝ ∗ runtime w None }})%I.

  Definition field_spec field (api : loc) : iProp Σ :=
    (□ ∀ p x w, ⌜is_type model w x⌝ -∗ receiver p x -∗ runtime w None -∗ WP call_ptr api p
      {{ v, receiver p x ∗ object_post runtime owned_ref (field_call model field x w) v }})%I.

  Variable comparisons : comparison_model W O E.

  Definition comparison_post kind op x y w v : iProp Σ :=
    match kind with
    | Rich => object_post runtime owned_ref (compare_call comparisons op x y w) v
    | RichBool => bool_post (compare_bool comparisons op x y w) v
    | UnicodeRich => (optional_ref owned_ref (Some (unicode_comparison comparisons op x y w)) v ∗
                       runtime w None)%I
    end.

  Definition comparison_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p q i x y op w, ⌜val_to_Z i i32 = Some (comparison_code op)⌝ -∗
      receiver p x -∗ receiver q y -∗ runtime w None -∗
      WP Call (Val api) [Val p; Val q; Val i] {{ v, receiver p x ∗ receiver q y ∗
        comparison_post kind op x y w v }})%I.
End Calls.
