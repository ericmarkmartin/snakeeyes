From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch IntegerCell ReserveCells ReserveFields
  ASCIIMask UTF8FillCode UTF8FillFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Inductive writer_path :=
  | WriterSmall
  | WriterBytes (owner : loc)
  | WriterPrivate (owner type : loc).

Definition writer_small path := if path is WriterSmall then true else false.

Definition writer_start (wr : loc) path :=
  match path with
  | WriterSmall => wr at{struct_bytes_writer}ₗ "small_buffer"
  | WriterBytes owner | WriterPrivate owner _ => owner at{struct_bytesobject}ₗ "ob_sval"
  end.

Definition writer_end wr path bytes := writer_start wr path +ₗ Z.of_nat (length (bytes : list byte)).

Lemma writer_offsets wr owner :
  (wr at{struct_bytes_writer}ₗ "buffer") = wr ∧
  (wr at{struct_bytes_writer}ₗ "use_small_buffer") = wr +ₗ 32 ∧
  writer_start wr WriterSmall = wr +ₗ 36 ∧
  writer_start wr (WriterBytes owner) = owner +ₗ 32 ∧
  ly_size struct_bytes_writer = 552%nat ∧ ly_size struct_bytesobject = 40%nat.
Proof. split; last done. change (wr +ₗ 0 = wr). by rewrite shift_loc_0. Qed.

Section Buffer.
  Context `{!refinedcG Σ}.

  (* A private temporary must regain the entire type field on
     close. The ordinary borrowed bytes route still allows a
     fractional field whose type is existential. *)
  Definition writer_owner wr path : iProp Σ :=
    match path with
    | WriterSmall => emp
    | WriterBytes owner => pointer_word wr owner ∗ loc_in_bounds owner 40 ∗ ∃ t, object_type owner t
    | WriterPrivate owner t =>
        pointer_word wr owner ∗ loc_in_bounds owner 40 ∗ pointer_word (owner +ₗ 8) t
    end%I.

  Definition writer_fields wr path :=
    (loc_in_bounds wr 552 ∗
      integer_field (wr +ₗ 32) i32 (bool_to_Z (writer_small path)) ∗ writer_owner wr path)%I.

  Definition writer_payload wr path bytes :=
    (writer_fields wr path ∗ writer_start wr path ↦ scan_bytes bytes)%I.

  Lemma writer_payload_bounds wr path bytes :
    writer_payload wr path bytes -∗
    loc_in_bounds (writer_start wr path) 0 ∗ loc_in_bounds (writer_end wr path bytes) 0.
  Proof.
    iIntros "[_ Hdata]".
    iDestruct (heap_mapsto_loc_in_bounds with "Hdata") as "#Hb".
    rewrite /scan_bytes length_fmap.
    iSplit; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
    iApply (loc_in_bounds_offset with "Hb"); first done. all: simpl; unfold addr; lia.
  Qed.

  (* A zero length output need not own a first byte. Its live stack
     record or bytes header witnesses the common allocation instead. *)
  Lemma writer_payload_alive wr path bytes :
    writer_payload wr path bytes -∗ alloc_alive_loc (writer_end wr path bytes).
  Proof.
    iIntros "[(_ & Hflag & Howner) _]". destruct path as [|owner|owner t].
    - iDestruct "Hflag" as "(_ & %v & %Hv & Hflag)".
      iApply (alloc_alive_loc_mono (wr +ₗ 32)); first done.
      iApply (heap_mapsto_alive with "Hflag"). by rewrite (val_to_Z_length _ _ _ Hv).
    - iDestruct "Howner" as "(_ & _ & %t & _ & _ & %q & Htype)".
      iPoseProof (heap_mapsto_alive with "Htype") as "Hlive".
      { by rewrite val_of_loc_n_length. }
      by iApply (alloc_alive_loc_mono with "Hlive").
    - iDestruct "Howner" as "(_ & _ & _ & Htype)".
      iPoseProof (heap_mapsto_alive with "Htype") as "Hlive".
      { by rewrite val_of_loc_n_length. }
      by iApply (alloc_alive_loc_mono with "Hlive").
  Qed.

  Theorem wp_PyBytes_AS_STRING api owner :
    fntbl_entry api impl_PyBytes_AS_STRING -∗ loc_in_bounds owner 40 -∗
    WP call_ptr api owner {{ r, ⌜r = val_of_loc (owner +ₗ 32)⌝ }}.
  Proof.
    iIntros "Hfn #Hb".
    iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /AddrOf /=. wps_bind.
    iPoseProof (read_local _ owner Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    iPoseProof (read_embedded _ _ _ struct_bytesobject "ob_sval" ltac:(by eexists)
      with "Hb Hcast") as "#Hread".
    iApply ("Hread" with "Ha"). iIntros "Ha". iApply wps_return.
    iSplit; last done. by iApply (forget_pointer with "Ha").
  Qed.
End Buffer.
