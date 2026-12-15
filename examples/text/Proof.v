From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Forward Slices CString Text.
From SnakeEyes.Examples.Text Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition limits : list parameter := [("start", IntOp ssize_t); ("stop", IntOp ssize_t)].
Definition range_args sub : list parameter := [("obj", PtrOp); ("sub", sub)] ++ limits.
Definition directed sub := range_args sub ++ [("direction", IntOp i32)].

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_ordinal client api :
    fntbl_entry client (impl_client_ordinal api) -∗
    ordinal_spec model runtime owned_ref api -∗ ordinal_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (i n w Hi) "Hw".
    iApply (wp_forward_scalar i32 _ _ _ n with "Hfn"); first done.
    iApply ("Hapi" with "[] Hw"). done.
  Qed.

  Lemma wp_read client api :
    fntbl_entry client (impl_client_read api) -∗
    read_spec model runtime receiver api -∗ read_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i x s n w Hi) "Hp Hw".
    iApply (wp_forward_index _ _ _ _ n with "Hfn"); first done.
    iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_from_object client api :
    fntbl_entry client (impl_client_from_object api) -∗
    from_object_spec model runtime receiver owned_ref api -∗ from_object_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x s w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_identifier client api :
    fntbl_entry client (impl_client_identifier api) -∗
    identifier_spec model runtime receiver api -∗ identifier_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x s w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_substring client api :
    fntbl_entry client (impl_client_substring api) -∗
    substring_spec model runtime receiver owned_ref api -∗ substring_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i j x s a b w Hi Hj) "Hp Hw".
    iApply (wp_forward (("obj", PtrOp) :: limits) client api (slice_args p i j) with "Hfn");
      [check_forwarder | check_arguments |].
    iApply ("Hapi" with "[] [] Hp Hw"); done.
  Qed.

  Definition two_strings kind :=
    match kind with CompareText => impl_client_compare | ContainsText => impl_client_contains
                   | ConcatText => impl_client_concat end.

  Lemma wp_two_strings kind client api :
    fntbl_entry client (two_strings kind api) -∗
    text_binary_spec model runtime receiver owned_ref kind api -∗
    text_binary_spec model runtime receiver owned_ref kind client.
  Proof.
    destruct kind; iIntros "#Hfn #Hapi !>" (p q x y s t w) "Hp Hq Hw";
      iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_bytes kind client api :
    fntbl_entry client (match kind with CompareASCII => impl_client_compare_ascii api
                                      | EqualUTF8 => impl_client_equal_utf8 api end) -∗
    bytes_spec model runtime receiver kind api -∗ bytes_spec model runtime receiver kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x s bytes w Hbytes) "Hp Hq Hw".
    destruct kind; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_equal_size client api :
    fntbl_entry client (impl_client_equal_size api) -∗
    sized_spec model runtime receiver api -∗ sized_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q i x s bytes w Hi) "Hp Hq Hw".
    iApply (wp_forward [("obj", PtrOp); ("str", PtrOp); ("size", IntOp ssize_t)]
      client api [val_of_loc p; val_of_loc q; i] with "Hfn"); [check_forwarder | check_arguments |].
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_count client api :
    fntbl_entry client (impl_client_count api) -∗
    count_spec model runtime receiver api -∗ count_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q i j x y s t a b w Hi Hj) "Hp Hq Hw".
    iApply (wp_forward (range_args PtrOp) client api [val_of_loc p; val_of_loc q; i; j] with "Hfn");
      [check_forwarder | check_arguments |].
    iApply ("Hapi" with "[] [] Hp Hq Hw"); done.
  Qed.

  Lemma wp_search kind client api :
    fntbl_entry client (match kind with FindText => impl_client_find api
                                      | MatchEnd => impl_client_tailmatch api end) -∗
    search_spec model runtime receiver kind api -∗ search_spec model runtime receiver kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q i j d x y s t a b dir w Hi Hj Hd) "Hp Hq Hw".
    iPoseProof ("Hapi" $! p q i j d x y s t a b dir w with "[] [] [] Hp Hq Hw") as "Hcall"; try done.
    destruct kind; iApply (wp_forward (directed PtrOp) client api
      [val_of_loc p; val_of_loc q; i; j; d] with "Hfn Hcall"); (check_forwarder || check_arguments).
  Qed.

  Lemma wp_find_char client api :
    fntbl_entry client (impl_client_find_char api) -∗
    find_char_spec model runtime receiver api -∗ find_char_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p c i j d x s ch a b dir w Hc Hi Hj Hd) "Hp Hw".
    iApply (wp_forward (directed (IntOp u32)) client api [val_of_loc p; c; i; j; d] with "Hfn");
      [check_forwarder | check_arguments |].
    iApply ("Hapi" with "[] [] [] [] Hp Hw"); done.
  Qed.

  Corollary wp_read_at client api p i x s n w c :
    val_to_Z i ssize_t = Some n -> Indexed.at_index s n = Some c ->
    fntbl_entry client (impl_client_read api) -∗ read_spec model runtime receiver api -∗
    text_arg model receiver p w x s -∗ runtime w None -∗
    WP call_index client p i {{ v, ⌜val_to_Z v u32 = Some c⌝ ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hc) "Hfn Hapi Hp Hw".
    iApply (wp_read_known model runtime receiver client p i x s n w c Hi Hc
      with "[Hfn Hapi] Hp Hw"). by iApply (wp_read with "Hfn Hapi").
  Qed.

  (* A substitution cached by a previous handler takes precedence,
     even if the handler has since been replaced. *)
  Corollary wp_cached_equal client api p q i x s data w :
    val_to_Z i ssize_t = Some (character_count data) -> utf8_cache model w x = Some data ->
    fntbl_entry client (impl_client_equal_size api) -∗ sized_spec model runtime receiver api -∗
    text_arg model receiver p w x s -∗ byte_buffer q data -∗ runtime w None -∗
    WP Call (Val client) [Val p; Val q; Val i]
      {{ v, ⌜val_to_Z v i32 = Some 1⌝ ∗ receiver p x ∗ byte_buffer q data ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hcache) "Hfn Hapi Hp Hq Hw".
    iApply (wp_sized_known model runtime receiver client p q i x s data w 1 Hi
      with "[Hfn Hapi] Hp Hq Hw").
    - rewrite /equal_utf8_at Hcache /same_text. destruct (List.list_eq_dec BinInt.Z.eq_dec data data); done.
    - by iApply (wp_equal_size with "Hfn Hapi").
  Qed.
End Clients.
