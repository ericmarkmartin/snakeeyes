From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Ssize Integer Errors.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Integer Exception Errors.
From SnakeEyes.Examples.Integer Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ThreadCounts ThreadClients
  LongFrame LongDispatch LongError LongCounts.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable tls t : loc.
  Local Notation heap := (object_heap Id).
  Local Notation receiver := (counted_receiver γ ptr).
  Variable env : long_symbols.
  Variable indicator : indicator_symbols.
  Variable payload : heap -> Id -> option Z.
  Variable rest : heap -> iProp Σ.

  (* The C failure sentinel can be a successful result. This client
     executes the real PyErr_Occurred and reads an empty indicator.
     No error literals, class globals or setter are needed. *)
  Lemma wp_linked_minus_one (exception_id : E -> Id) client api occurred p o h :
    let rt := long_thread γ ptr outside exception_id tls t payload rest in
    payload h o = Some (-1) ->
    fntbl_entry client (impl_client_conversion_error occurred api) -∗
    fntbl_entry api (long_body env) -∗ long_entries env -∗
    indicator_entries tls indicator occurred -∗
    receiver p o -∗ rt h None -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ receiver p o ∗ rt h None }}.
  Proof.
    iIntros (rt Hminus) "Hclient Hapi Hentries Hindicator Hp Hw".
    iPoseProof (counted_long_access γ ptr outside exception_id tls t payload rest) as "#Haccess".
    iPoseProof (wp_PyLong_fits _ _ _ _ _ _ _ _ _ Hminus ltac:(done)
      with "Hapi Hentries Haccess Hp Hw") as "Hlong".
    iDestruct (wp_counted_indicator γ ptr outside exception_id tls t (long_heap ptr payload rest)
      with "Hindicator") as "[_ #Hoccurred]".
    iApply (wp_after_unary with "Hclient Hlong"). iIntros (v) "(_ & Hp & Hw)".
    iApply (wp_wand with "(Hoccurred Hw)"). iIntros (u) "[%Hu Hw]". by iFrame.
  Qed.

  Variable model : error_model heap Id E.
  Variable classes : conversion_error -> Id.
  Local Notation raise := (conversion_raise model classes).
  Local Notation exception_id := (instance (exceptions model)).
  Local Notation exception_type := (exception_address ptr exception_id).
  Local Notation runtime := (conversion_runtime γ ptr outside tls t model classes payload env rest).
  Local Notation inner := (setter_runtime γ ptr outside tls t model classes payload rest).
  Local Notation setter := (set_string_spec model inner receiver (long_set_string env)).
  Local Notation resources := (long_heap ptr payload (conversion_rest γ ptr model classes env rest)).

  Lemma wp_linked_as_ssize client api p o h :
    fntbl_entry client (impl_client_as_ssize api) -∗
    fntbl_entry api (long_body env) -∗ long_entries env -∗ setter -∗
    receiver p o -∗ runtime h None -∗
    WP call_ptr client p {{ as_ssize_post payload raise runtime receiver p o h }}.
  Proof.
    iIntros "Hclient Hapi Hentries Hsetter Hp Hw".
    iApply (wp_as_ssize_client with "Hclient [Hapi Hentries Hsetter] Hp Hw").
    by iApply (wp_counted_PyLong_AsSsize_t with "Hapi Hentries Hsetter").
  Qed.

  Lemma wp_linked_conversion_probe client api occurred p o h :
    fntbl_entry client (impl_client_conversion_error occurred api) -∗
    fntbl_entry api (long_body env) -∗ long_entries env -∗ setter -∗
    indicator_entries tls indicator occurred -∗ receiver p o -∗ runtime h None -∗
    WP call_ptr client p {{ conversion_probe_post payload raise runtime receiver exception_type p o h }}.
  Proof.
    iIntros "Hclient Hapi Hentries Hsetter Hindicator Hp Hw".
    iPoseProof (wp_counted_PyLong_AsSsize_t with "Hapi Hentries Hsetter") as "#Hlong".
    iDestruct (wp_counted_indicator γ ptr outside exception_id tls t resources
      with "Hindicator") as "[_ #Hoccurred]".
    by iApply (wp_conversion_probe with "Hclient Hlong Hoccurred Hp Hw").
  Qed.

  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Local Notation state := (thread_rest γ ptr exception_id tls t resources).

  Lemma wp_linked_discard_conversion client helper api occurred clear deps step restore dealloc check p o h :
    fntbl_entry client (impl_client_discard_conversion api helper) -∗
    fntbl_entry helper (impl_client_clear_and_check clear occurred) -∗
    fntbl_entry api (long_body env) -∗ long_entries env -∗ setter -∗
    indicator_entries tls indicator occurred -∗
    clear_entries indicator deps clear step restore dealloc check -∗
    deallocate_last γ ptr outside state finalize dealloc -∗ receiver p o -∗ runtime h None -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ receiver p o ∗
      match as_ssize (max_int ssize_t) (payload h o) with
      | Returned _ => runtime h None
      | Raised why => ∃ e pending after, ⌜raise why h e pending⌝ ∗
          ⌜released outside finalize (exception_id e) None pending after⌝ ∗ runtime after None
      end }}.
  Proof.
    iIntros "Hclient Hhelper Hapi Hentries Hsetter Hindicator Hclear Hfree Hp Hw".
    iPoseProof (wp_counted_PyLong_AsSsize_t with "Hapi Hentries Hsetter") as "#Hlong".
    iDestruct (wp_counted_indicator γ ptr outside exception_id tls t resources
      with "Hindicator") as "[#Hthread #Hoccurred]".
    iPoseProof (wp_counted_clear with "Hthread Hclear Hfree") as "#Hreset".
    by iApply (wp_discard_conversion with "Hclient Hhelper Hlong Hreset Hoccurred Hp Hw").
  Qed.
End Clients.
