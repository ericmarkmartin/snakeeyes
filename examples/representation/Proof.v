From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Representation.
From SnakeEyes.Iris Require Import Temporary ReuseInput.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Codecs Representation WithTemporary.
From SnakeEyes.Examples.Representation Require Import Code.

Definition render_client op :=
  match op with Repr => impl_client_repr | Str => impl_client_str
              | Ascii => impl_client_ascii | AsBytes => impl_client_bytes end.
Definition buffer_client kind :=
  match kind with Bytes => impl_client_bytes_from | ByteArray => impl_client_bytearray_from end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : render_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_render op client api :
    fntbl_entry client (render_client op api) -∗ render_spec model runtime receiver owned_ref op api -∗
    render_spec model runtime receiver owned_ref op client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p arg w) "Hp Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  (* The caller needs no assumptions about which __repr__ implementation
     is selected to establish the ASCII range on every successful return. *)
  Lemma wp_ascii client api p arg w :
    fntbl_entry client (impl_client_ascii api) -∗
    render_spec model runtime receiver owned_ref Ascii api -∗
    live_argument receiver p arg -∗ runtime w None -∗ WP call_ptr client p {{ v,
      live_argument receiver p arg ∗ ∃ out after, new_ref_result runtime owned_ref out after v ∗
      ⌜match out with
       | Returned y => exists s, string_view (strings (codecs model)) after y s /\ Forall ascii_range s
       | Raised _ => True
       end⌝ }}.
  Proof.
    iIntros "#Hfn #Hapi Hp Hw".
    iPoseProof (wp_render Ascii with "Hfn Hapi") as "#Hclient".
    iApply (wp_render_ascii with "Hclient Hp Hw").
  Qed.

  Lemma wp_format client api :
    fntbl_entry client (impl_client_format api) -∗ format_spec model runtime receiver owned_ref api -∗
    format_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x spec w) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_exact_string_format client api p x w :
    exact_string (strings (codecs model)) w x = true ->
    fntbl_entry client (impl_client_format api) -∗ format_spec model runtime receiver owned_ref api -∗
    receiver p x -∗ runtime w None -∗ WP call_pair client p NULL_loc {{ v, receiver p x ∗
      optional_ref owned_ref (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hx) "#Hfn #Hapi Hp Hw". iPoseProof (wp_format with "Hfn Hapi") as "#Hclient".
    by iApply (wp_format_empty with "Hclient Hp Hw").
  Qed.

  Lemma wp_buffer_from kind client api :
    fntbl_entry client (buffer_client kind api) -∗ buffer_from_spec model runtime receiver owned_ref kind api -∗
    buffer_from_spec model runtime receiver owned_ref kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    destruct kind; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_bytes_repr client api :
    fntbl_entry client (impl_client_bytes_repr api) -∗ bytes_repr_spec model runtime receiver owned_ref api -∗
    bytes_repr_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i x smart data w Hi Hbytes) "Hp Hw".
    iApply (wp_forward_int i32 _ _ _ _ smart with "Hfn"); first done.
    iApply ("Hapi" with "[] [] Hp Hw"); done.
  Qed.

  Corollary wp_reject_integer client api p x w :
    exact_integer model w x = true ->
    fntbl_entry client (impl_client_bytes_from api) -∗
    buffer_from_spec model runtime receiver owned_ref Bytes api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ receiver p x ∗
      ∃ e after, runtime after (Some e) }}.
  Proof.
    iIntros (Hx) "Hfn Hapi Hp Hw".
    iPoseProof (wp_buffer_from Bytes with "Hfn Hapi") as "H".
    by iApply (wp_bytes_from_integer with "H Hp Hw").
  Qed.

  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_repr_twice client api drop p arg w :
    fntbl_entry client (impl_client_repr_twice api drop) -∗
    render_spec model runtime receiver owned_ref Repr api -∗
    decref_spec runtime owned_ref release drop -∗ owned_test owned_ref wp_if_precond -∗
    live_argument receiver p arg -∗ runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p arg ∗
      object_post runtime owned_ref (Runtime.Effects.chain (render model Repr arg)
        (λ tmp, cleanup release tmp (render model Repr arg)) w) v }}.
  Proof.
    rewrite render_spec_equiv. iIntros "Hfn #Hapi Hdrop Htest Hp Hw".
    by iApply (wp_reuse_input runtime (live_argument receiver) owned_ref release
      (render model Repr) (render model Repr) client api api drop p arg w
      with "Hfn Hapi Hapi Hdrop Htest Hp Hw").
  Qed.

  Lemma wp_ascii_bytes client make encoder drop p arg w :
    fntbl_entry client (impl_client_ascii_bytes make encoder drop) -∗
    render_spec model runtime receiver owned_ref Ascii make -∗
    encoder_spec (codecs model) runtime receiver owned_ref ASCII encoder -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    live_argument receiver p arg -∗ runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p arg ∗
      object_post runtime owned_ref (ascii_bytes model release arg w) v }}.
  Proof. exact (wp_ascii_bytes_calls model runtime receiver owned_ref release
    client make encoder drop p arg w). Qed.

  Corollary wp_ascii_bytes_contents client make encoder drop p arg w :
    release_keeps_bytes model release ->
    fntbl_entry client (impl_client_ascii_bytes make encoder drop) -∗
    render_spec model runtime receiver owned_ref Ascii make -∗
    encoder_spec (codecs model) runtime receiver owned_ref ASCII encoder -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    live_argument receiver p arg -∗ runtime w None -∗
    WP call_ptr client p {{ v, live_argument receiver p arg ∗
      ∃ out after, new_ref_result runtime owned_ref out after v ∗
        ⌜match out with
         | Returned encoded => exists contents, Forall ascii_range contents /\
             buffer (codecs model) Bytes after encoded = Some contents
         | Raised e => ascii_bytes model release arg w (Raised e) after
         end⌝ }}.
  Proof.
    iIntros (Hstable) "Hfn Hmake Henc Hdrop Hloan Hp Hw".
    iPoseProof (wp_ascii_bytes client make encoder drop p arg w
      with "Hfn Hmake Henc Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hout". iExists out, after. iFrame.
    iPureIntro. destruct out as [encoded|e]; last done.
    destruct (ascii_bytes_return model release arg w encoded after Hstable Hstep)
      as (obj & mid & contents & _ & _ & Hrange & Hbytes). by exists contents.
  Qed.
End Clients.
