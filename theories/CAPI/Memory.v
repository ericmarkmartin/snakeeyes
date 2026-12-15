From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Contract Memory.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Binding.
Require SnakeEyes.CAPI.WideText.

Definition size_arg v n := val_to_Z v size_t = Some n.
Definition zero_byte := MByte byte0 None.

Section Memory.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The bytes can be split and reassembled while the ticket stays
     with its owner. The ticket records the old extent and domain. *)
  Definition owned_block d (p : loc) (data : val) : iProp Σ :=
    (token d p (length data) ∗ p ↦ data)%I.

  Definition pointer_result {A} (call : A -> expr) : binding Σ A loc :=
    caesium_binding call (λ v p, val_to_loc v = Some p).

  Definition malloc_api d (api : loc) :=
    malloc_spec NULL_loc zero_byte (max_int ssize_t) size_arg owned_block d
      (pointer_result (λ v : val, Call (Val api) [Val v])).

  Definition calloc_api d (api : loc) :=
    calloc_spec NULL_loc zero_byte (max_int ssize_t) size_arg owned_block d
      (pointer_result (λ a : val * val, Call (Val api) [Val a.1; Val a.2])).

  Definition realloc_api d (api : loc) :=
    realloc_spec NULL_loc (max_int ssize_t) size_arg owned_block d
      (pointer_result (λ a : loc * val, call_index api a.1 a.2)).

  Definition free_api d (api : loc) :=
    free_spec NULL_loc owned_block d (projected_binding (call_ptr api) (λ _, tt)).

  Lemma wp_free_null d api :
    free_api d api -∗ WP call_ptr api NULL_loc {{ _, emp }}.
  Proof.
    iIntros "#Hfree". iApply ("Hfree" $! NULL_loc None with "[]"). done.
  Qed.

  Lemma wp_free_block d api p data :
    free_api d api -∗ owned_block d p data -∗ WP call_ptr api p {{ _, emp }}.
  Proof.
    iIntros "#Hfree Hblock". iApply ("Hfree" $! p (Some data) with "Hblock").
  Qed.

  (* Wide string copies come from the PyMem domain. Their physical
     bytes and release permission are precisely a block in that domain. *)
  Theorem wide_copy_free api :
    free_api MemDomain api -∗ WideText.free_api (token MemDomain) api.
  Proof.
    iIntros "#Hfree". iApply WideText.free_consumer. iIntros "!>" (p data) "Ht Hb".
    by iApply (wp_free_block with "Hfree [$Ht $Hb]").
  Qed.

  Lemma wp_calloc_oversized d api a b n k :
    size_arg a n -> size_arg b k -> max_int ssize_t < n * k ->
    calloc_api d api -∗ WP Call (Val api) [Val a; Val b] {{ v, ⌜val_to_loc v = Some NULL_loc⌝ }}.
  Proof.
    iIntros (Ha Hb Hbig) "Hapi".
    iPoseProof (run_calloc_overflow NULL_loc zero_byte (max_int ssize_t) size_arg owned_block d
      (pointer_result (λ x : val * val, Call (Val api) [Val x.1; Val x.2])) a b n k
      Ha Hb Hbig with "Hapi") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (p) "[%Hv ->]". done.
  Qed.

  Lemma wp_resize_oversized d api p data v n :
    size_arg v n -> max_int ssize_t < n ->
    realloc_api d api -∗ owned_block d p data -∗
    WP call_index api p v {{ r, ⌜val_to_loc r = Some NULL_loc⌝ ∗ owned_block d p data }}.
  Proof.
    iIntros (Hv Hbig) "Hapi Hdata".
    iPoseProof (run_realloc_oversized NULL_loc (max_int ssize_t) size_arg owned_block d
      (pointer_result (λ a : loc * val, call_index api a.1 a.2))
      p (Some data) v n Hv Hbig with "Hapi Hdata") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "H". iDestruct "H" as (q Hr) "[-> $]". done.
  Qed.
End Memory.
