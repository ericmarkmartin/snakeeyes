From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize UnicodeErrors.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Status CString.

Section UnicodeErrors.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : unicode_error_model W O E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition get_attr_spec kind attr (api : loc) : iProp Σ :=
    (□ ∀ p x e w, ⌜error_instance model kind w x e⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p x ∗
        object_post runtime owned_ref (get_attr model kind attr w e) v }})%I.

  (* The status reports failure independently of the position, which can
     be -1. On failure the caller retains even the original slot contents. *)
  Definition position_post kind side x e p slot old w v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜get_position model kind side w e out after⌝ ∗
      int_result runtime (λ _ : Z, 0) out after v ∗
      match out with
      | Returned n => ∃ data, ⌜val_to_Z data ssize_t = Some n⌝ ∗ slot ↦ data
      | Raised _ => slot ↦ old
      end)%I.

  Definition get_position_spec kind side (api : loc) : iProp Σ :=
    (□ ∀ p slot old x e w, ⌜error_instance model kind w x e⌝ -∗
      ⌜has_layout_loc slot (it_layout ssize_t)⌝ -∗ ⌜has_layout_val old (it_layout ssize_t)⌝ -∗
      receiver p x -∗ slot ↦ old -∗ runtime w None -∗
      WP call_pair api p slot {{ position_post kind side x e p slot old w }})%I.

  Definition set_position_spec kind side (api : loc) : iProp Σ :=
    (□ ∀ p i x e n w err, ⌜error_instance model kind w x e⌝ -∗
      ⌜val_to_Z i ssize_t = Some (ssize_value n)⌝ -∗ receiver p x -∗ runtime w err -∗
      WP call_index api p i {{ v, receiver p x ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
        ∃ after, ⌜set_position model kind side x e n w after⌝ ∗ runtime after err }})%I.

  Definition set_reason_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p q x e bytes w, ⌜error_instance model kind w x e⌝ -∗
      receiver p x -∗ cstring q bytes -∗ runtime w None -∗ WP call_pair api p q
      {{ v, receiver p x ∗ cstring q bytes ∗ ∃ out after,
        ⌜set_reason model e bytes w out after⌝ ∗ int_result runtime status_code out after v }})%I.

  (* Only the object buffer is sized. Encoding and reason are terminated
     UTF-8 inputs. Start and end are independent signed values. *)
  Definition create_spec (api : loc) : iProp Σ :=
    (□ ∀ (p q r : loc) size lo hi encoding bytes start stop reason w,
      ⌜val_to_Z size ssize_t = Some (Z.of_nat (length bytes))⌝ -∗
      ⌜val_to_Z lo ssize_t = Some (ssize_value start)⌝ -∗
      ⌜val_to_Z hi ssize_t = Some (ssize_value stop)⌝ -∗
      cstring p encoding -∗ byte_buffer q bytes -∗ cstring r reason -∗ runtime w None -∗
      WP Call (Val api) [Val p; Val q; Val size; Val lo; Val hi; Val r]
      {{ v, cstring p encoding ∗ byte_buffer q bytes ∗ cstring r reason ∗
        object_post runtime owned_ref (create model encoding bytes start stop reason w) v }})%I.
End UnicodeErrors.
