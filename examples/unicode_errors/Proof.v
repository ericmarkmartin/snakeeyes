From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Text UnicodeErrors.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Ternary Forward Reference Status UnicodeErrors.
From SnakeEyes.Examples.UnicodeErrors Require Import Code.

(* Translation errors have no encoding getter. *)
Inductive query :=
| GetEncoding (decode : bool) | GetObject (kind : error_kind) | GetReason (kind : error_kind).

Definition attr_client op :=
  match op with
  | GetEncoding true => (DecodeError, Encoding, impl_client_decode_encoding)
  | GetEncoding false => (EncodeError, Encoding, impl_client_encode_encoding)
  | GetObject DecodeError => (DecodeError, Input, impl_client_decode_object)
  | GetObject EncodeError => (EncodeError, Input, impl_client_encode_object)
  | GetObject TranslateError => (TranslateError, Input, impl_client_translate_object)
  | GetReason DecodeError => (DecodeError, Reason, impl_client_decode_reason)
  | GetReason EncodeError => (EncodeError, Reason, impl_client_encode_reason)
  | GetReason TranslateError => (TranslateError, Reason, impl_client_translate_reason)
  end.

Definition position_clients kind side :=
  match kind, side with
  | DecodeError, Start => (impl_client_decode_start, impl_client_decode_set_start)
  | DecodeError, End => (impl_client_decode_end, impl_client_decode_set_end)
  | EncodeError, Start => (impl_client_encode_start, impl_client_encode_set_start)
  | EncodeError, End => (impl_client_encode_end, impl_client_encode_set_end)
  | TranslateError, Start => (impl_client_translate_start, impl_client_translate_set_start)
  | TranslateError, End => (impl_client_translate_end, impl_client_translate_set_end)
  end.

Definition reason_client kind :=
  match kind with
  | DecodeError => impl_client_decode_set_reason
  | EncodeError => impl_client_encode_set_reason
  | TranslateError => impl_client_translate_set_reason
  end.

Inductive probe := DecodeStart | EncodeEnd.
Definition probe_client op :=
  match op with DecodeStart => impl_client_decode_roundtrip | EncodeEnd => impl_client_encode_roundtrip end.
Definition probe_kind op := match op with DecodeStart => DecodeError | EncodeEnd => EncodeError end.
Definition probe_side op := match op with DecodeStart => Start | EncodeEnd => End end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : unicode_error_model W O E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_attr op client api :
    let '(kind, attr, fn) := attr_client op in
    fntbl_entry client (fn api) -∗ get_attr_spec model runtime receiver owned_ref kind attr api -∗
    get_attr_spec model runtime receiver owned_ref kind attr client.
  Proof.
    destruct op as [[]|[]|[]]; iIntros "#Hfn #Hapi !>" (p x e w Hx) "Hp Hw";
      iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Lemma wp_get_position kind side client api :
    fntbl_entry client ((position_clients kind side).1 api) -∗
    get_position_spec model runtime receiver kind side api -∗
    get_position_spec model runtime receiver kind side client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p slot old x e w Hx Hslot Hold) "Hp Hslot Hw".
    have Hbody : (position_clients kind side).1 api = impl_client_decode_start api
      by destruct kind, side; done.
    rewrite Hbody. iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "[] [] [] Hp Hslot Hw"); done.
  Qed.

  Lemma wp_set_position kind side client api :
    fntbl_entry client ((position_clients kind side).2 api) -∗
    set_position_spec model runtime receiver kind side api -∗
    set_position_spec model runtime receiver kind side client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i x e n w err Hx Hi) "Hp Hw".
    have Hbody : (position_clients kind side).2 api = impl_client_decode_set_start api
      by destruct kind, side; done.
    rewrite Hbody. iApply (wp_forward_index _ _ _ _ (ssize_value n) with "Hfn"); first done.
    iApply ("Hapi" with "[] [] Hp Hw"); done.
  Qed.

  Lemma wp_set_reason kind client api :
    fntbl_entry client (reason_client kind api) -∗ set_reason_spec model runtime receiver kind api -∗
    set_reason_spec model runtime receiver kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x e bytes w Hx) "Hp Hq Hw".
    destruct kind; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_create client api :
    fntbl_entry client (impl_client_create api) -∗ create_spec model runtime owned_ref api -∗
    create_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r size lo hi enc data start stop reason w Hsize Hlo Hhi)
      "Hp Hq Hr Hw".
    iApply (wp_forward [("encoding", PtrOp); ("buf", PtrOp); ("size", IntOp ssize_t);
      ("start", IntOp ssize_t); ("end", IntOp ssize_t); ("reason", PtrOp)]
      client api [val_of_loc p; val_of_loc q; size; lo; hi; val_of_loc r] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] [] [] Hp Hq Hr Hw"); done.
  Qed.

  Lemma wp_bad_input kind side client api p slot old x e w why :
    error_instance model kind w x e -> read_member model kind Input w e = Raised why ->
    has_layout_loc slot (it_layout ssize_t) -> has_layout_val old (it_layout ssize_t) ->
    fntbl_entry client ((position_clients kind side).1 api) -∗
    get_position_spec model runtime receiver kind side api -∗ receiver p x -∗
    slot ↦ old -∗ runtime w None -∗ WP call_pair client p slot {{ v, receiver p x ∗
      slot ↦ old ∗ ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      ∃ ex after, ⌜attr_failure model Input why w ex after⌝ ∗ runtime after (Some ex) }}.
  Proof.
    iIntros (Hx Hbad Hslot Hold) "#Hfn #Hapi Hp Hslot Hw".
    iPoseProof (wp_get_position kind side with "Hfn Hapi") as "#Hclient".
    iPoseProof ("Hclient" $! p slot old x e w with "[] [] [] Hp Hslot Hw") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as (out after Hread) "[Hr Hslot]".
    destruct (get_invalid_position _ _ _ _ _ _ _ _ Hbad Hread) as (ex & -> & Hex).
    iDestruct "Hr" as "[%Hv Hw]". iFrame "Hslot". iSplit; first done. iExists ex, after. by iFrame.
  Qed.

  (* The client stores an arbitrary signed offset and immediately reads the
     clipped value. The stored offset remains unchanged by the getter. *)
  Lemma wp_roundtrip op client get set p i slot old x e n w obj data :
    error_instance model (probe_kind op) w x e ->
    read_member model (probe_kind op) Input w e = Returned (obj, data) ->
    val_to_Z i ssize_t = Some (ssize_value n) ->
    has_layout_loc slot (it_layout ssize_t) -> has_layout_val old (it_layout ssize_t) ->
    fntbl_entry client (probe_client op get set) -∗
    get_position_spec model runtime receiver (probe_kind op) (probe_side op) get -∗
    set_position_spec model runtime receiver (probe_kind op) (probe_side op) set -∗
    receiver p x -∗ slot ↦ old -∗ runtime w None -∗
    WP call_three client p i slot {{ v, receiver p x ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
      ∃ after result, ⌜set_position model (probe_kind op) (probe_side op) x e n w after⌝ ∗
        ⌜val_to_Z result ssize_t = Some (clip (probe_side op) (character_count data) (ssize_value n))⌝ ∗
        slot ↦ result ∗ runtime after None }}.
  Proof.
    iIntros (Hx Hobj Hi Hslot Hold) "Hfn #Hget #Hset Hp Hslot Hw".
    have Hbody : probe_client op get set = impl_client_decode_roundtrip get set by destruct op; done.
    have Hlen := val_to_Z_length _ _ _ Hi.
    rewrite Hbody. iApply (wp_three client (IntOp ssize_t) with "Hfn"); first exact Hlen.
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    rewrite /three_env /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iApply (wp_deref with "Hb"); [by right|apply val_to_of_loc|exact Hb|exact Hlen|].
    iNext. iIntros (st') "Hb". rewrite (mem_cast_id_int _ _ _ Hi).
    iPoseProof ("Hset" $! p i x e n w None with "[] [] Hp Hw") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (status) "(Hp & _ & Hafter)".
    iDestruct "Hafter" as (mid Hset) "Hw".
    have Hinstance := proj1 (proj2 Hset).
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st'') "Ha". rewrite mem_cast_id_loc.
    iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|apply val_of_loc_n_length|].
    iNext. iIntros (st3) "Hc". rewrite mem_cast_id_loc.
    iPoseProof ("Hget" $! p slot old x e mid with "[] [] [] Hp Hslot Hw") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hp Hpost]".
    iDestruct "Hpost" as (out after Hget) "[Hr Hslot]".
    destruct (set_get_position _ _ _ _ _ _ _ _ _ _ _ _ Hobj Hset Hget) as [-> ->].
    iDestruct "Hr" as "[%Hv Hw]". iDestruct "Hslot" as (result Hresult) "Hslot".
    iApply wps_return.
    iSplitL "Ha". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
    iSplitL "Hb". { iExists i. by iFrame. }
    iSplitL "Hc". { iExists (val_of_loc slot). iFrame. eauto using val_of_loc_n_length. }
    iFrame "Hp". iSplit; first done. iExists mid, result. by iFrame.
  Qed.
  (* A negative output position need not be an error. The successful
     getter writes -1 on an empty byte input and returns status zero. *)
  Corollary wp_empty_start client get set p i slot old x e n w obj :
    error_instance model DecodeError w x e ->
    read_member model DecodeError Input w e = Returned (obj, []) ->
    val_to_Z i ssize_t = Some (ssize_value n) ->
    has_layout_loc slot (it_layout ssize_t) -> has_layout_val old (it_layout ssize_t) ->
    fntbl_entry client (impl_client_decode_roundtrip get set) -∗
    get_position_spec model runtime receiver DecodeError Start get -∗
    set_position_spec model runtime receiver DecodeError Start set -∗
    receiver p x -∗ slot ↦ old -∗ runtime w None -∗
    WP call_three client p i slot {{ v, receiver p x ∗ ⌜val_to_Z v i32 = Some 0⌝ ∗
      ∃ after result, ⌜set_position model DecodeError Start x e n w after⌝ ∗
        ⌜val_to_Z result ssize_t = Some (-1)⌝ ∗ slot ↦ result ∗ runtime after None }}.
  Proof.
    iIntros (Hx Hobj Hi Hslot Hold) "Hfn Hget Hset Hp Hslot Hw".
    iPoseProof (wp_roundtrip DecodeStart client get set p i slot old x e n w obj []
      Hx Hobj Hi Hslot Hold with "Hfn Hget Hset Hp Hslot Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & Hpost)".
    iDestruct "Hpost" as (after result Hset Hresult) "[Hslot Hw]".
    change (val_to_Z result ssize_t = Some (clip Start 0 (ssize_value n))) in Hresult.
    rewrite (proj1 (clip_empty _)) in Hresult. iExists after, result. by iFrame.
  Qed.
End Clients.
