From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Text.
From SnakeEyes.Iris Require Import Contract Effects.
Require SnakeEyes.Iris.Text.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference CString Slices Status Ssize
  Binding ObjectCall.

Inductive text_binary := CompareText | ContainsText | ConcatText.
Inductive text_bytes := CompareASCII | EqualUTF8.
Inductive search_kind := FindText | MatchEnd.
Definition query_for kind := match kind with FindText => Find | MatchEnd => Tail end.
Definition character_value v n := val_to_Z v u32 = Some n.
Definition integer_value v n := val_to_Z v i32 = Some n.

Definition pair_expr api (a : loc * loc) := call_pair api a.1 a.2.
Definition sized_expr (api : loc) (a : loc * loc * val) :=
  Call (Val api) [Val a.1.1; Val a.1.2; Val a.2].
Definition count_expr (api : loc) (a : loc * loc * val * val) :=
  let '(p,q,i,j) := a in Call (Val api) [Val p; Val q; Val i; Val j].
Definition search_expr (api : loc) (a : loc * loc * val * val * val) :=
  let '(p,q,i,j,d) := a in Call (Val api) [Val p; Val q; Val i; Val j; Val d].
Definition find_expr (api : loc) (a : loc * val * val * val * val) :=
  let '(p,c,i,j,d) := a in Call (Val api) [Val p; Val c; Val i; Val j; Val d].

Section Text.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition text_arg := Iris.Text.argument model receiver.

  Definition numeric it sentinel (action : api_result Z E -> W -> Prop) v : iProp Σ :=
    (∃ out after, ⌜action out after⌝ ∗
      let '(n, err) := encode_result id sentinel out in
      ⌜val_to_Z v it = Some n⌝ ∗ runtime after err)%I.

  Definition numeric_binding {A} it sentinel (call : A -> expr) : binding Σ A (api_result Z E) :=
    caesium_binding call (λ v out, val_to_Z v it = Some (encode_result id sentinel out).1).

  (* The sentinel is independent of the payload. Find returns -1 for
     ordinary absence and -2 for an exception. ReadChar returns UINT_MAX. *)
  Lemma numeric_equiv {A} it sentinel (call : A -> expr) p action w (R : iProp Σ) :
    WP call p {{ v, R ∗ numeric it sentinel (action w) v }} ⊣⊢
    run_effect runtime (numeric_binding it sentinel call) p action w (λ _ _, R).
  Proof.
    iSplit; iIntros "H"; iApply (wp_wand with "H"); iIntros (v) "H".
    - iDestruct "H" as "[HR H]". iDestruct "H" as (out after Hout) "H".
      iExists out. destruct out; iDestruct "H" as "[$ Hw]"; iExists after; by iFrame.
    - iDestruct "H" as (out Hv after Hout) "[$ Hw]".
      iExists out, after. destruct out; by iFrame.
  Qed.

  Definition ordinal_spec (api : loc) :=
    Iris.Text.ordinal_spec model runtime integer_value
      (object_binding owned_ref (λ i, Call (Val api) [Val i])).

  Definition read_entry api :=
    numeric_binding u32 (max_int u32) (λ a : loc * val, call_index api a.1 a.2).

  Definition read_spec api := Iris.Text.read_spec model runtime receiver index_value (read_entry api).

  Definition from_object_spec api :=
    Iris.Text.from_object_spec model runtime receiver (object_binding owned_ref (call_ptr api)).

  Definition identifier_spec api :=
    Iris.Text.identifier_spec model runtime receiver
      (caesium_binding (call_ptr api) (λ v b, integer_value v (bool_code b))).

  Definition substring_spec (api : loc) :=
    Iris.Text.substring_spec model runtime receiver index_value
      (object_binding owned_ref (λ a : loc * val * val,
        Call (Val api) (Val <$> slice_args a.1.1 a.1.2 a.2))).

  Definition text_binary_spec kind api :=
    match kind with
    | CompareText => Iris.Text.compare_spec model runtime receiver (int_binding id (pair_expr api))
    | ContainsText => Iris.Text.contains_spec model runtime receiver (int_binding id (pair_expr api))
    | ConcatText => Iris.Text.concat_spec model runtime receiver (object_binding owned_ref (pair_expr api))
    end.

  Definition bytes_spec kind api :=
    Iris.Text.bytes_spec model runtime receiver cstring
      (match kind with CompareASCII => true | EqualUTF8 => false end)
      (caesium_binding (pair_expr api) integer_value).

  Definition sized_spec api :=
    Iris.Text.sized_spec model runtime receiver index_value byte_buffer
      (caesium_binding (sized_expr api) integer_value).

  Definition search_post request p q x y s t a b w v : iProp Σ :=
    (receiver p x ∗ receiver q y ∗ numeric ssize_t (search_error request)
      (Iris.Text.query_step model request s t a b w) v)%I.

  Definition count_spec api :=
    Iris.Text.count_spec model runtime receiver index_value
      (numeric_binding ssize_t (search_error Count) (count_expr api)).

  Definition search_spec kind api :=
    Iris.Text.search_spec model runtime receiver index_value integer_value (query_for kind)
      (numeric_binding ssize_t (search_error (query_for kind 0)) (search_expr api)).

  Definition find_char_spec api :=
    Iris.Text.find_char_spec model runtime receiver index_value integer_value character_value
      (caesium_binding (find_expr api) index_value).

  Lemma wp_read_known api p i x s n w c :
    val_to_Z i ssize_t = Some n -> at_index s n = Some c ->
    read_spec api -∗ text_arg p w x s -∗ runtime w None -∗
    WP call_index api p i {{ v, ⌜val_to_Z v u32 = Some c⌝ ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hc) "Hapi Hp Hw".
    iPoseProof (Iris.Text.run_read_known model runtime receiver index_value (read_entry api)
      p i x s n w c Hi Hc with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hv ->) "[$ $]". done.
  Qed.

  Lemma wp_search_call kind api p q i j d x y s t a b dir w :
    val_to_Z i ssize_t = Some a -> val_to_Z j ssize_t = Some b -> val_to_Z d i32 = Some dir ->
    search_spec kind api -∗ text_arg p w x s -∗ text_arg q w y t -∗ runtime w None -∗
    WP Call (Val api) [Val p; Val q; Val i; Val j; Val d]
      {{ search_post (query_for kind dir) p q x y s t a b w }}.
  Proof.
    iIntros (Hi Hj Hd) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p q i j d x y s t a b dir w with "[//] [//] [//] Hp Hq Hw") as "H".
    iEval (rewrite -numeric_equiv) in "H".
    iApply (wp_wand with "H"). iIntros (v) "[[$ $] H]". destruct kind; done.
  Qed.

  Lemma wp_sized_known api p q i x s data w n :
    val_to_Z i ssize_t = Some (character_count data) -> equal_utf8_at model w x s data = n ->
    sized_spec api -∗ text_arg p w x s -∗ byte_buffer q data -∗ runtime w None -∗
    WP Call (Val api) [Val p; Val q; Val i]
      {{ v, ⌜val_to_Z v i32 = Some n⌝ ∗ receiver p x ∗ byte_buffer q data ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hn) "Hapi Hp Hq Hw".
    iPoseProof (Iris.Text.run_sized_known model runtime receiver index_value byte_buffer
      (caesium_binding (sized_expr api) integer_value) p q i x s data w n Hi Hn
      with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (r Hv ->) "($ & $ & $)". done.
  Qed.
End Text.
