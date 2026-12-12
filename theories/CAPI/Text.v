From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference CString Slices Status.

Inductive text_binary := CompareText | ContainsText | ConcatText.
Inductive text_bytes := CompareASCII | EqualUTF8.
Inductive search_kind := FindText | MatchEnd.
Definition query_for kind := match kind with FindText => Find | MatchEnd => Tail end.

Section Text.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition text_arg p w x s : iProp Σ :=
    (receiver p x ∗ ⌜string_view model w x s⌝)%I.

  Definition numeric it sentinel (action : api_result Z E -> W -> Prop) v : iProp Σ :=
    (∃ out after, ⌜action out after⌝ ∗
      let '(n, err) := encode_result id sentinel out in
      ⌜val_to_Z v it = Some n⌝ ∗ runtime after err)%I.

  Definition ordinal_spec (api : loc) : iProp Σ :=
    (□ ∀ i n w, ⌜val_to_Z i i32 = Some n⌝ -∗ runtime w None -∗
      WP Call (Val api) [Val i] {{ object_post runtime owned_ref (ordinal model n w) }})%I.

  Definition read_spec (api : loc) : iProp Σ :=
    (□ ∀ p i x s n w, ⌜val_to_Z i ssize_t = Some n⌝ -∗ text_arg p w x s -∗ runtime w None -∗
      WP call_index api p i {{ v, receiver p x ∗ numeric u32 (max_int u32) (read_char model s n w) v }})%I.

  Definition from_object_spec (api : loc) : iProp Σ :=
    (□ ∀ p x s w, text_arg p w x s -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p x ∗ object_post runtime owned_ref (from_object model x s w) v }})%I.

  Definition identifier_spec (api : loc) : iProp Σ :=
    (□ ∀ p x s w, text_arg p w x s -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p x ∗ ⌜val_to_Z v i32 = Some (bool_code (identifier model s))⌝ ∗
        runtime w None }})%I.

  Definition substring_spec (api : loc) : iProp Σ :=
    (□ ∀ p i j x s a b w, ⌜val_to_Z i ssize_t = Some a⌝ -∗ ⌜val_to_Z j ssize_t = Some b⌝ -∗
      text_arg p w x s -∗ runtime w None -∗ WP Call (Val api) (Val <$> slice_args p i j)
        {{ v, receiver p x ∗ object_post runtime owned_ref (substring model x s a b w) v }})%I.

  Definition binary_result kind s t w v : iProp Σ :=
    match kind with
    | CompareText => (⌜val_to_Z v i32 = Some (compare_text s t)⌝ ∗ runtime w None)%I
    | ContainsText => numeric i32 (-1) (answer model true (contains_text s t) w) v
    | ConcatText => object_post runtime owned_ref (build model (s ++ t) w) v
    end.

  Definition text_binary_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p q x y s t w, text_arg p w x s -∗ text_arg q w y t -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ receiver q y ∗ binary_result kind s t w v }})%I.

  Definition bytes_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p q x s bytes w, ⌜kind = CompareASCII -> Forall (λ n, n < 128) bytes⌝ -∗
      text_arg p w x s -∗ cstring q bytes -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ cstring q bytes ∗
        ⌜val_to_Z v i32 = Some ((match kind with CompareASCII => compare_ascii
                                             | EqualUTF8 => equal_utf8 end) s bytes)⌝ ∗ runtime w None }})%I.

  Definition sized_spec (api : loc) : iProp Σ :=
    (□ ∀ p q i x s bytes w, ⌜val_to_Z i ssize_t = Some (Z.of_nat (length bytes))⌝ -∗
      text_arg p w x s -∗ byte_buffer q bytes -∗ runtime w None -∗
      WP Call (Val api) [Val p; Val q; Val i] {{ v, receiver p x ∗ byte_buffer q bytes ∗
        ⌜val_to_Z v i32 = Some (equal_utf8 s bytes)⌝ ∗ runtime w None }})%I.

  Definition search_post request p q x y s t a b w v : iProp Σ :=
    (receiver p x ∗ receiver q y ∗ numeric ssize_t (search_error request)
      (answer model (allocates request) (search request s t a b) w) v)%I.

  Definition count_spec (api : loc) : iProp Σ :=
    (□ ∀ p q i j x y s t a b w, ⌜val_to_Z i ssize_t = Some a⌝ -∗ ⌜val_to_Z j ssize_t = Some b⌝ -∗
      text_arg p w x s -∗ text_arg q w y t -∗ runtime w None -∗
      WP Call (Val api) [Val p; Val q; Val i; Val j] {{ search_post Count p q x y s t a b w }})%I.

  Definition search_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p q i j d x y s t a b dir w, ⌜val_to_Z i ssize_t = Some a⌝ -∗ ⌜val_to_Z j ssize_t = Some b⌝ -∗
      ⌜val_to_Z d i32 = Some dir⌝ -∗ text_arg p w x s -∗ text_arg q w y t -∗ runtime w None -∗
      WP Call (Val api) [Val p; Val q; Val i; Val j; Val d]
        {{ search_post (query_for kind dir) p q x y s t a b w }})%I.

  Definition find_char_spec (api : loc) : iProp Σ :=
    (□ ∀ p c i j d x s ch a b dir w, ⌜val_to_Z c u32 = Some ch⌝ -∗
      ⌜val_to_Z i ssize_t = Some a⌝ -∗ ⌜val_to_Z j ssize_t = Some b⌝ -∗ ⌜val_to_Z d i32 = Some dir⌝ -∗
      text_arg p w x s -∗ runtime w None -∗ WP Call (Val api) [Val p; Val c; Val i; Val j; Val d]
        {{ v, receiver p x ∗ ⌜val_to_Z v ssize_t = Some (search (Find dir) s [ch] a b)⌝ ∗ runtime w None }})%I.
End Text.
