From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs WideText BuildStrings.
From SnakeEyes.Iris Require Import Contract BuildInput BuildStrings.
From SnakeEyes.CAPI Require Import Forward Reference CString Ssize BuildInput Vararg.
Require SnakeEyes.CAPI.VaList SnakeEyes.CAPI.WideText.
Local Open Scope list_scope.

Definition pointer k :=
  match k with WideString => VaList.WideString | _ => VaList.CString end.

Definition args (p : loc) (a : input) :=
  VaList.Ptr (pointer (format_kind a)) p ::
    match count a with Some n => [VaList.Integer ssize_t n] | None => [] end.

Definition signature k (sized : bool) :=
  Pointer (pointer k) :: (if sized then [Number ssize_t] else []).

Section Text.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable cm : codec_model W O E.
  Variable wm : wide_model W O E.
  Variable none : O.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation action := (convert cm wm none).

  Definition storage p a :=
    (⌜valid (max_int ssize_t) a⌝ ∗
      match data a with
      | None => ⌜p = NULL_loc⌝
      | Some s =>
          match format_kind a with
          | WideString => CAPI.WideText.source p
              (if scan (count a) then -1 else character_count s) (Some s)
          | _ => if scan (count a) then cstring p s else byte_buffer p s
          end
      end)%I.

  Definition string_api kinds := direct spelling args storage action runtime owned kinds.
  Definition string_va := va_api spelling args storage action runtime owned.

  Local Notation fmt := (format spelling).

  Definition post f p a w v :=
    (fmt f a ∗ storage p a ∗ object_post runtime owned (action a w) v)%I.

  Lemma wp_unsized api f p k s w :
    string_api (signature k false) api -∗ fmt f (Input k None s) -∗
    storage p (Input k None s) -∗ runtime w None -∗
    WP Call (Val api) [Val f.1;Val p] {{ post f p (Input k None s) w }}.
  Proof.
    refine (wp_build spelling args storage action runtime owned (signature k false)
      api f [val_of_loc p] p (Input k None s) w eq_refl _). by constructor.
  Qed.

  Lemma wp_sized api f p k v n s w :
    index_value v n ->
    string_api (signature k true) api -∗ fmt f (Input k (Some n) s) -∗
    storage p (Input k (Some n) s) -∗ runtime w None -∗
    WP Call (Val api) [Val f.1;Val p;Val v] {{ post f p (Input k (Some n) s) w }}.
  Proof.
    intros Hv. refine (wp_build spelling args storage action runtime owned (signature k true)
      api f [val_of_loc p;v] p (Input k (Some n) s) w eq_refl _).
    constructor; first done. by constructor.
  Qed.

  Lemma wp_copy project api f p cursor a w :
    string_va project api -∗ fmt f a -∗ VaList.active project cursor (args p a) -∗
    storage p a -∗ runtime w None -∗
    WP cursor_call api (f,cursor) {{ v, fmt f a ∗ VaList.active project cursor (args p a) ∗
      storage p a ∗ object_post runtime owned (action a w) v }}.
  Proof.
    exact (wp_cursor spelling args storage action runtime owned project api f cursor p a w).
  Qed.
End Text.
