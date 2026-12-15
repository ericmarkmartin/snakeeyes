From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number HashInteger MethodHash Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Number.
From SnakeEyes.CPython Require Import SizeDispatch HashDispatch HashApi
  ReferenceCounts LongValue LongFields LongDispatch LongError LongCounts LongHashFrame LongHash.
From SnakeEyes.Examples.Number Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.

  Definition long_hash_code env target : iProp Σ :=
    (fntbl_entry (fn_loc target) (long_hash_body env WordViews) ∗ long_hash_entries env WordViews)%I.

  (* No other callbacks or exception machinery are needed on a known
     integer path. Both the dispatch fields and all digits are restored. *)
  Theorem wp_long_hash_client env casts client api dispatch target p t tag ds n :
    long_encoding tag ds n -> long_hash_supported casts tag ->
    fntbl_entry client (impl_client_hash api) -∗ hash_code api dispatch -∗
    fntbl_entry (fn_loc target) (long_hash_body env casts) -∗ long_hash_entries env casts -∗
    object_type p t -∗ hash_word t (Some target) -∗ long_cells p tag ds -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v ssize_t = Some (hash_Z (integer_hash domain64 n))⌝ ∗
      object_type p t ∗ hash_word t (Some target) ∗ long_cells p tag ds }}.
  Proof.
    iIntros (Henc Hpos) "Hclient Hcode Hfn Hentries Htype Hslot Hcells".
    iApply (wp_forward_ptr with "Hclient").
    iApply (wp_hash_dispatch _ _ _ _ _ false with "Hcode Htype Hslot"). iIntros "Htype Hslot".
    iPoseProof (wp_long_hash_mode _ _ _ p _ _ _ Henc Hpos with "Hfn Hentries") as "#Hread".
    iApply ("Hread" with "Hcells"). iIntros (v Hv) "Hcells". by iFrame.
  Qed.

  Lemma wp_long_hash_payload {W O E} (runtime : W -> option E -> iProp Σ)
      (receiver : loc -> O -> iProp Σ) (payload : W -> O -> option Z)
      env target p x w n :
    payload w x = Some n ->
    long_hash_code env target -∗ long_access payload runtime receiver -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr (fn_loc target) p {{ v,
      ⌜val_to_Z v ssize_t = Some (hash_Z (integer_hash domain64 n))⌝ ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hn) "[Hfn Hentries] #Haccess Hp Hw".
    iDestruct ("Haccess" $! p x w) as "[_ Hdigits]". iEval (rewrite Hn) in "Hdigits".
    iDestruct ("Hdigits" with "[$Hp $Hw]") as (tag ds Henc) "[Hcells Hclose]".
    iPoseProof (wp_snakeeyes_long_hash _ _ p _ _ _ Henc with "Hfn Hentries") as "#Hread".
    iApply ("Hread" with "Hcells"). iIntros (v Hv) "Hcells".
    iSplit; first done. by iApply "Hclose".
  Qed.
End Clients.

Section Profile.
  Context `{!refinedcG Σ} {W A S E : Type} `{Countable Id}.
  Variable profile : hash_profile W Id A S E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable locate : hash_slot S -> addr.
  Local Notation payload := (hash_payload (validation profile)).

  (* Only reachable receiver/world pairs need a payload. Other objects
     in the same abstract world may have no integer representation. *)
  Definition builtin_integer_payload : iProp Σ :=
    (□ ∀ p x w, ⌜hash_lookup profile w x = Some BuiltinIntegerHash⌝ -∗
      receiver p x -∗ runtime w None -∗ ⌜is_Some (payload w x)⌝)%I.

  Theorem builtin_integer_handler env :
    limits profile = domain64 ->
    long_hash_code env (locate BuiltinIntegerHash) -∗
    long_access payload runtime receiver -∗ builtin_integer_payload -∗
    hash_handler_spec runtime receiver (hash_lookup profile) (hash_handler profile)
      locate BuiltinIntegerHash.
  Proof.
    iIntros (Hlimits) "#Hcode #Haccess #Hpayload !>". iIntros (p x w Hslot) "Hp Hw".
    iAssert (⌜is_Some (payload w x)⌝)%I as %[n Hn].
    { by iApply ("Hpayload" with "[] Hp Hw"). }
    iPoseProof (wp_long_hash_payload _ _ _ _ _ _ _ _ _ Hn with "Hcode Haccess Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & $ & Hw)".
    iExists (Returned (integer_hash domain64 n)), w. iSplit; last by iFrame.
    iPureIntro. exists n. by rewrite Hlimits.
  Qed.
End Profile.

Section Counted.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable exception_id : E -> Id.
  Variable tls t : loc.
  Variable payload : object_heap Id -> Id -> option Z.
  Variable rest : object_heap Id -> iProp Σ.
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation rt := (long_thread γ ptr outside exception_id tls t payload rest).

  Corollary wp_counted_long_hash env target p x w n :
    payload w x = Some n ->
    long_hash_code env target -∗ receiver p x -∗ rt w None -∗
    WP call_ptr (fn_loc target) p {{ v,
      ⌜val_to_Z v ssize_t = Some (hash_Z (integer_hash domain64 n))⌝ ∗ receiver p x ∗ rt w None }}.
  Proof.
    iIntros (Hn) "Hcode Hp Hw".
    iPoseProof (counted_long_access γ ptr outside exception_id tls t payload rest) as "#Haccess".
    by iApply (wp_long_hash_payload _ _ _ _ _ _ _ _ _ Hn with "Hcode Haccess Hp Hw").
  Qed.
End Counted.

Section Example.
  Context `{!refinedcG Σ}.
  Local Open Scope Z_scope.

  (* Last rotation wraps the left shift, then adding the low digit
     forces subtraction. Negation yields -1, so the C client sees -2. *)
  Local Notation digits := [1; 2^30-1; 2^30-3; 0; 2].
  Local Notation number := (- ((2^60-1) * (2^61-1) + 1)).

  Corollary wp_five_digit_hash env client api dispatch target p t :
    fntbl_entry client (impl_client_hash api) -∗ hash_code api dispatch -∗
    long_hash_code env target -∗ object_type p t -∗ hash_word t (Some target) -∗
    long_cells p 42 digits -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (-2)⌝ ∗
      object_type p t ∗ hash_word t (Some target) ∗ long_cells p 42 digits }}.
  Proof.
    have Henc : long_encoding 42 digits number.
    { change number with (magnitude 0 digits * digit_sign 42). apply Multiple; [done|done|by right|].
      repeat constructor; done. }
    have Hhash : hash_Z (integer_hash domain64 number) = -2 by done.
    iIntros "Hclient Hcode [Hfn Hentries] Htype Hslot Hcells".
    iPoseProof (wp_long_hash_client _ WordViews _ _ _ _ _ _ _ _ _ Henc I
      with "Hclient Hcode Hfn Hentries Htype Hslot Hcells") as "H".
    by iEval (rewrite Hhash) in "H".
  Qed.
End Example.
