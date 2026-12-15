From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Conversion.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Conversion.
From SnakeEyes.Examples.Conversion Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : conversion_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition convert_client op :=
    match op with
    | AsIndex => impl_client_index
    | AsLong => impl_client_long
    | AsFloat => impl_client_float
    end.

  Lemma wp_convert_client op client api p o w :
    fntbl_entry client (convert_client op api) -∗
    conversion_spec model runtime receiver owned_ref op api -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr client p {{ conversion_post runtime receiver owned_ref p o (convert_call model op o w) }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_base_client client api p i radix o w :
    val_to_Z i i32 = Some radix ->
    fntbl_entry client (impl_client_to_base api) -∗
    base_spec model runtime receiver owned_ref api -∗ receiver p o -∗ runtime w None -∗
    WP call_index client p i {{ conversion_post runtime receiver owned_ref p o (base_call model o radix w) }}.
  Proof.
    iIntros (Hi) "Hfn #Hapi Hp Hw". iApply (wp_forward_int i32 _ _ _ _ radix with "Hfn"); first done.
    iApply ("Hapi" $! p i radix o w with "[] Hp Hw"). done.
  Qed.

  Lemma wp_index_size_client client api p q o err w :
    valid_error model w err ->
    fntbl_entry client (impl_client_number_ssize api) -∗ index_size_spec model runtime receiver api -∗
    receiver p o -∗ live_argument receiver q err -∗ runtime w None -∗
    WP call_pair client p q {{ index_size_post model runtime receiver p q o err w }}.
  Proof.
    iIntros (Hvalid) "Hfn #Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_exact_conversion_client op client api p x w :
    conversion_path op (feature model w x) = AlreadyExact ->
    fntbl_entry client (convert_client op api) -∗
    conversion_spec model runtime receiver owned_ref op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hexact) "Hfn Hapi Hp Hw".
    iPoseProof (wp_convert_exact model runtime receiver owned_ref op api p x w Hexact
      with "Hapi Hp Hw") as "H". destruct op; by iApply (wp_forward_ptr with "Hfn H").
  Qed.

  Lemma wp_invalid_base_client client api p i n x w :
    val_to_Z i i32 = Some n -> ¬ valid_base n ->
    fntbl_entry client (impl_client_to_base api) -∗
    base_spec model runtime receiver owned_ref api -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, ⌜invalid_base model n w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hi Hbad) "Hfn Hapi Hp Hw". iApply (wp_forward_int i32 _ _ _ _ n with "Hfn"); first done.
    by iApply (wp_bad_radix with "Hapi Hp Hw").
  Qed.

  Lemma wp_clip_client client api p x w n mid :
    (∀ out after, index_value model x w out after -> out = Returned n ∧ after = mid) ->
    fntbl_entry client (impl_client_number_ssize api) -∗ index_size_spec model runtime receiver api -∗
    receiver p x -∗ runtime w None -∗
    WP call_pair client p NULL_loc {{ v, ⌜val_to_Z v ssize_t = Some (clip_index (max_int ssize_t) n)⌝ ∗
      receiver p x ∗ runtime mid None }}.
  Proof.
    iIntros (Hknown) "Hfn Hapi Hp Hw". iApply (wp_forward_pair with "Hfn").
    iPoseProof (wp_index_clipped model runtime receiver api p NULL_loc x w n mid Hknown
      with "Hapi Hp [//] Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & _ & $)".
  Qed.

  Lemma wp_index_raised_client client api p q x err w e mid :
    valid_error model w err ->
    (∀ out after, index_value model x w out after -> out = Raised e ∧ after = mid) ->
    fntbl_entry client (impl_client_number_ssize api) -∗ index_size_spec model runtime receiver api -∗
    receiver p x -∗ live_argument receiver q err -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      receiver p x ∗ live_argument receiver q err ∗ runtime mid (Some e) }}.
  Proof.
    iIntros (Hvalid Hknown) "Hfn Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    by iApply (wp_index_raised model runtime receiver api p q x err w e mid
      with "Hapi Hp Hq Hw").
  Qed.
End Clients.
