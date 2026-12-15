From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Representation.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Representation.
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
    iApply (wp_wand with "(Hclient Hp Hw)"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as (out after Haction) "Hr". iExists out, after. iFrame.
    iPureIntro. destruct out; [eapply ascii_success; eassumption|done].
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
    iPoseProof ("Hclient" $! p NULL_loc x None w with "Hp [] Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & _ & Hpost)".
    iDestruct "Hpost" as (out after Hout) "Hr".
    rewrite /format_call /format_body Hx in Hout. destruct Hout as [-> ->]. done.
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
End Clients.
