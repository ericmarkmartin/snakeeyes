From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text TextTransform.
From SnakeEyes.CAPI Require Import Binary Indexed Ternary Reference CString Text.

Section Transform.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : transform_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Let tm := text_ops model.

  (* NULL means whitespace splitting or, for join, the space character.
     Python None is an object and cannot stand in for either NULL. *)
  Definition split_spec dir (api : loc) : iProp Σ :=
    (□ ∀ p q i x y s sep limit w, ⌜val_to_Z i ssize_t = Some limit⌝ -∗
      ⌜optional_text model w y sep⌝ -∗ text_arg tm receiver p w x s -∗
      live_argument receiver q y -∗ runtime w None -∗ WP Call (Val api) [Val p; Val q; Val i]
      {{ v, receiver p x ∗ live_argument receiver q y ∗
         object_post runtime owned_ref (split_call model dir y sep limit s w) v }})%I.

  Definition partition_spec dir (api : loc) : iProp Σ :=
    (□ ∀ p q x y s sep w, text_arg tm receiver p w x s -∗ text_arg tm receiver q w y sep -∗
      runtime w None -∗ WP call_pair api p q {{ v, receiver p x ∗ receiver q y ∗
        object_post runtime owned_ref (partition_call model dir sep s w) v }})%I.

  Definition splitlines_spec (api : loc) : iProp Σ :=
    (□ ∀ p i x s flag w, ⌜val_to_Z i i32 = Some flag⌝ -∗ text_arg tm receiver p w x s -∗
      runtime w None -∗ WP call_index api p i {{ v, receiver p x ∗
        object_post runtime owned_ref (splitlines_call model flag s w) v }})%I.

  Definition replace_spec (api : loc) : iProp Σ :=
    (□ ∀ p q r i x y z s old new limit w, ⌜val_to_Z i ssize_t = Some limit⌝ -∗
      text_arg tm receiver p w x s -∗ text_arg tm receiver q w y old -∗
      text_arg tm receiver r w z new -∗ runtime w None -∗
      WP Call (Val api) [Val p; Val q; Val r; Val i] {{ v, receiver p x ∗ receiver q y ∗
        receiver r z ∗ object_post runtime owned_ref (replace_call model x old new limit s w) v }})%I.

  Definition join_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x y sep w, ⌜optional_text model w x sep⌝ -∗ live_argument receiver p x -∗
      receiver q y -∗ runtime w None -∗ WP call_pair api p q
      {{ v, live_argument receiver p x ∗ receiver q y ∗
        object_post runtime owned_ref (join_call model sep y w) v }})%I.

  Definition percent_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x args s w, text_arg tm receiver p w x s -∗ receiver q args -∗
      runtime w None -∗ WP call_pair api p q {{ v, receiver p x ∗ receiver q args ∗
        object_post runtime owned_ref (percent_format model x args s w) v }})%I.

  Definition translate_spec (api : loc) : iProp Σ :=
    (□ ∀ p q r x table s errors w, text_arg tm receiver p w x s -∗ receiver q table -∗
      optional_cstring r errors -∗ runtime w None -∗ WP call_three api p (val_of_loc q) r
      {{ v, receiver p x ∗ receiver q table ∗ optional_cstring r errors ∗
        object_post runtime owned_ref (translate_call model x table errors s w) v }})%I.
End Transform.
