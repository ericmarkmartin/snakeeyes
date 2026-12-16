From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary Forward.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitReserve TupleReserve
  BytesHeap BytesSimple BytesViewGuard BytesNewFrame BytesNewRow BytesNewMemory
  BytesReallocFrame BytesReallocBinding BytesReallocReserve ByteArrayConcatFrame
  BytesConcatFrame BytesConcatViews BytesConcatBuffer BytesConcatAccess BytesConcatFresh
  BytesAppendTail BytesAppendInput BytesAppendRecord BytesAppendGrow.
Require SnakeEyes.CPython.ProtocolCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable thread interp cls mt : loc.
  Local Notation input := (bc_input d γ κ ptr outside f).
  Local Notation heap := (reserve_heap env c pool thread interp cls mt).
  Local Notation recovery := (recovered env c pool thread interp cls mt).
  Implicit Types (xs ys : list byte).

  Definition ip_published a pv flags xs x i ys w state :=
    (type_flags (bn_type (br_new a)) flags ∗ input x i ys w ∗
      ((pointer_word pv NULL_loc ∗ recovery state) ∨
       ∃ q, ⌜Z.of_nat (bytes_extent (length (xs ++ ys))) ≤ max_int i64 ∧
             q.2 ≠ (ptr x).2 ∧ ∀ y, live w y -> q.2 ≠ (ptr y).2⌝ ∗
        pointer_word pv q ∗ bc_result token (br_new a) q (xs ++ ys) ∗ heap state None))%I.

  Lemma ip_publish a pv flags xs x i ys w state :
    ip_result token a pv flags (xs ++ ys) (input x i ys w) (recovery state) (heap state None) -∗
    ip_published a pv flags xs x i ys w state.
  Proof.
    iIntros "($ & Hinput & [Hfail|(%q & %Hbound & Hp & Hout & Hw)])".
    - iFrame "Hinput". by iLeft.
    - iDestruct (bc_input_apart with "Hinput Hout") as %Hapart.
      iFrame "Hinput". iRight. iExists q. by iFrame.
  Qed.

  Theorem wp_concat_private api e a get_size N tbl pv p flags xs x i ys w state :
    ip_links e a -> bn_runtime (br_new a) = reserve_runtime pool ->
    bytes_flag flags = true -> bytes_count d x = Z.of_nat (length ys) ->
    xs ≠ [] -> ys ≠ [] -> Z.of_nat (length xs + length ys) ≤ max_int i64 ->
    fntbl_entry api (bc_body e) -∗
    fntbl_entry (bc_is e) (ProtocolCode.impl_Py_IS_TYPE (br_type a)) -∗
    bc_buffer_code d f (bc_buffers e) -∗ ip_copy_code e -∗
    br_bound token a (bc_resize e) get_size N tbl -∗
    bytes_bounds token (length xs + length ys) -∗
    recovery_entries env c pool (bn_oom (br_new a)) -∗
    pointer_word pv p -∗ bc_result token (br_new a) p xs -∗
    type_flags (bn_type (br_new a)) flags -∗ input x i ys w -∗ heap state None -∗
    WP call_pair api pv (ptr x) {{ _, ip_published a pv flags xs x i ys w state }}.
  Proof.
    iIntros (Hlinks Hrt Hflag Hsize Hxs Hys Hlimit)
      "Hapi His Hget Hcopy Hcode Hbounds Hoom Hp Hleft Hflags Hinput Hheap".
    iPoseProof (br_bind with "Hcode") as "Hservices".
    iPoseProof (ip_get_bytes _ _ _ _ _ _ _ _ _ _ _ Hsize with "Hget Hinput") as "Hright".
    iDestruct (br_reserve_paths _ _ _ _ _ _ _ _ _ Hrt with "Hoom Hheap") as "[Htrace Hpaths]".
    iPoseProof (wp_PyBytes_Concat_grow token api e a get_size pv p (ptr x) flags xs ys
      (input x i ys w) (recovery state) (heap state None) Hflag Hxs Hys Hlimit
      with "[$Hapi $His $Hcopy $Hservices $Hbounds] Hp Hleft Hflags Hright Htrace Hpaths")
      as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hresult". by iApply ip_publish.
  Qed.

  (* This is the generated Limited API client. A surviving address can
     equal the old destination, but cannot alias any live input row. *)
  Theorem wp_client_concat_private client api e a get_size N tbl pv p flags xs x i ys w state :
    ip_links e a -> bn_runtime (br_new a) = reserve_runtime pool ->
    bytes_flag flags = true -> bytes_count d x = Z.of_nat (length ys) ->
    xs ≠ [] -> ys ≠ [] -> Z.of_nat (length xs + length ys) ≤ max_int i64 ->
    fntbl_entry client (Code.impl_client_concat api) -∗
    fntbl_entry api (bc_body e) -∗
    fntbl_entry (bc_is e) (ProtocolCode.impl_Py_IS_TYPE (br_type a)) -∗
    bc_buffer_code d f (bc_buffers e) -∗ ip_copy_code e -∗
    br_bound token a (bc_resize e) get_size N tbl -∗
    bytes_bounds token (length xs + length ys) -∗
    recovery_entries env c pool (bn_oom (br_new a)) -∗
    pointer_word pv p -∗ bc_result token (br_new a) p xs -∗
    type_flags (bn_type (br_new a)) flags -∗ input x i ys w -∗ heap state None -∗
    WP call_pair client pv (ptr x) {{ _, ip_published a pv flags xs x i ys w state }}.
  Proof.
    iIntros (Hlinks Hrt Hflag Hsize Hxs Hys Hlimit)
      "Hclient Hapi His Hget Hcopy Hcode Hbounds Hoom Hp Hleft Hflags Hinput Hheap".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc pv; val_of_loc (ptr x)] with "Hclient"); [check_forwarder|check_arguments|].
    by iApply (wp_concat_private api e a get_size N tbl pv p flags xs x i ys w state
      Hlinks Hrt Hflag Hsize Hxs Hys Hlimit
      with "Hapi His Hget Hcopy Hcode Hbounds Hoom Hp Hleft Hflags Hinput Hheap").
  Qed.
End Client.
