From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Stack Branch Memory BufferLayout.
From SnakeEyes.CPython Require Import Fields ReserveFields ReserveCells IntegerCell UCS4Widen
  BufferStorage StoreMember Thread ReferenceWrappers WideCharRow BytesNewAmount
  ByteArrayNewCode ByteArrayNewFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_load_pointer_field P e l v base Φ :
    has_layout_loc l void* -> val_to_loc v = Some base ->
    reads_ptr P e l -∗ P -∗ l ↦ v -∗ (P -∗ l ↦ v -∗ Φ v) -∗
    WP (use{PtrOp} e)%E {{ Φ }}.
  Proof.
    iIntros (Hl Hv) "#Hfield HP Hword Hnext". wp_bind.
    iApply ("Hfield" with "HP"). iIntros "HP".
    iApply (wp_reference_load _ _ _ _ Hl Hv with "Hword"). iIntros "Hword".
    by iApply ("Hnext" with "HP Hword").
  Qed.

  (* The cleanup sees the failed allocation pointer. At this point
     no assignments have yet initialized the rest of the payload. *)
  Definition array_abort e p Φ :=
    (pointer_cell (p +ₗ 32) NULL_loc -∗ WP call_ptr (an_dec e) p
      {{ _, WP Call (Val (an_oom e)) [] {{ Φ }} }})%I.

  Lemma wps_array_abort e a b c d src n alloc p Φ :
    pointer_word a src -∗ integer_field b i64 n -∗ integer_field c i64 alloc -∗
    pointer_word d p -∗ pointer_cell (p +ₗ 32) NULL_loc -∗ array_abort e p Φ -∗
    WPs Goto "#11" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}.
  Proof.
    iIntros "Ha Hb Hc Hd Hdata Habort".
    iPoseProof (read_cast with "[]") as "#Hcast"; first iApply (read_cursor d p).
    array_new_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hcast" with "Hd"). iIntros "Hd".
    iApply (wp_wand with "(Habort Hdata)"). iIntros (u) "Hoom".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_wand with "Hoom"). iIntros (v) "Hpost". iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha". iPoseProof (forget_word with "Hd") as "Hd".
    iPoseProof (forget_integer with "Hb") as "Hb". iPoseProof (forget_integer with "Hc") as "Hc".
    by iFrame.
  Qed.

  Definition array_allocated base n :=
    (⌜base ≠ NULL_loc⌝ ∗ token MemDomain base (S n) ∗ byte_block base (S n))%I.

  Lemma wps_array_allocate e a b c d src n p Φ :
    Z.of_nat n < max_int i64 ->
    malloc_api token MemDomain (an_malloc e) -∗ loc_in_bounds p 56 -∗
    pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗
    c ↦|it_layout i64| -∗ pointer_word d p -∗ (p +ₗ 32) ↦|void*| -∗
    (array_abort e p Φ ∧
      ∀ base, array_allocated base n -∗
        pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗
        integer_field c i64 (Z.of_nat (S n)) -∗ pointer_word d p -∗
        pointer_word (p +ₗ 32) base -∗
        WPs Goto "#7" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}) -∗
    WPs Goto "#6" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}.
  Proof.
    iIntros (Hlimit) "#Hmalloc #Hp Ha Hb Hc Hd Hdata Hpaths".
    array_new_jump. wps_bind.
    iApply (wp_wchar_count _ _ _ Hlimit with "Hb"). iIntros (v Hv) "Hb".
    have Hsize : val_to_Z v i64 = Some (Z.of_nat (S n)) by rewrite Nat2Z.inj_succ /Z.succ.
    iApply (wps_set_integer _ _ _ _ _ _ _ Hsize with "Hc"). iIntros "Hc".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_bytes_unsigned with "Hc"). iIntros (size Hsz) "Hc".
    iPoseProof ("Hmalloc" $! size (Z.of_nat (S n)) with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "(%base & %Hr & Hresult)".
    iApply (wps_store_member struct_bytearrayobject "ob_bytes" _ PtrOp _ _ p
      with "[] Hp Hd Hdata"); [by eexists|done|exact (val_to_loc_length r (ex_intro _ _ Hr))|iApply read_cursor|].
    iIntros (Hdata) "Hd Hdata".
    wps_bind. iApply wp_left_operand.
    iPoseProof (read_cursor d p) as "#Hread".
    iPoseProof (read_embedded _ _ p struct_bytearrayobject "ob_bytes" ltac:(by eexists)
      with "Hp Hread") as "#Hfield".
    iApply (wp_load_pointer_field _ _ _ _ _ _ Hdata Hr with "Hfield Hd Hdata").
    iIntros "Hd Hdata".
    iDestruct "Hresult" as "[->|Halloc]".
    - iDestruct "Hpaths" as "[Hfail _]".
      iApply (wp_is_null _ _ Hr). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_array_abort with "Ha Hb Hc Hd [Hdata] Hfail"). iExists r. by iFrame.
    - iDestruct "Halloc" as (raw [Hnz [_ [Hlen _]]]) "[Hticket Hbytes]".
      destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hbase".
      iApply (wp_test_nonnull with "Hbase"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      array_new_jump. iDestruct "Hpaths" as "[_ Hsuccess]".
      iApply ("Hsuccess" $! base with "[Hticket Hbytes] Ha Hb Hc Hd [$Hdata]"); last done.
      have Hlen' := Nat2Z.inj _ _ Hlen. iEval (rewrite Hlen') in "Hticket".
      iSplit; first done. iFrame "Hticket". iExists raw. by iFrame.
  Qed.
End Allocate.
