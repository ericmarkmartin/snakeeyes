From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Binary Indexed.
From SnakeEyes.CPython Require Import Payload SequenceCheck TypeChecks FieldValidity
  ReserveCells GCHeader InitVar ObjectDropType ASCIIMask ByteArrayConcatFrame ByteArrayConcatSpan
  BytesNewFrame BytesNewRow BytesReallocFrame BytesReallocDispatch
  BytesConcatFrame BytesConcatGuard BytesConcatViews BytesAppendFrame BytesAppendCopy
  BytesAppendResize BytesAppend BytesAppendSpan.
Require SnakeEyes.CPython.TupleNewCode SnakeEyes.CPython.ProtocolCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ip_links e a :=
  bc_type e = bn_type (br_new a) ∧ bc_size e = br_size a ∧
  ac_type (bc_buffers e) = br_type a ∧ bc_count e = br_count a.

Section Private.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (xs ys : list byte) (C : iProp Σ) (Φ : val -> iProp Σ).

  Definition ip_entries api e a get_size :=
    (⌜ip_links e a⌝ ∗ fntbl_entry api (bc_body e) ∗
      fntbl_entry (bc_is e) (ProtocolCode.impl_Py_IS_TYPE (br_type a)) ∗
      fntbl_entry (br_count a) TupleNewCode.impl_Py_REFCNT ∗
      br_entries a (bc_resize e) get_size)%I.

  Lemma ip_exact e a api get_size p flags :
    ip_entries api e a get_size -∗
    bc_exact_read e p
      (type_word p (bn_type (br_new a)) ∗ type_flags (bn_type (br_new a)) flags) true.
  Proof.
    iIntros "(%Hlinks & _ & His & _ & _ & Htype & _)".
    destruct Hlinks as [Ht _]. rewrite /bc_exact_read Ht.
    iPoseProof (wp_Py_TYPE_word _ p (bn_type (br_new a)) with "Htype") as "#Hread".
    iPoseProof (int_field_valid (bn_type (br_new a)) ProtocolCode.struct__typeobject
      "tp_flags" u64 flags) as "#Hvalid".
    iPoseProof (read_Py_IS_TYPE_from with "Hvalid Hvalid Hread His") as "#Htest".
    iEval (rewrite /same_type bool_decide_eq_true_2; last done) in "Htest". done.
  Qed.

  Definition ip_operation e view pv n m Φ :=
    (if bool_decide (Z.of_nat (n + m) > max_int i64)
     then WP Call (Val (ac_oom (bc_buffers e))) [] {{ _, ip_error e view pv Φ }}
     else ∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (n + m))⌝ -∗
       WP call_index (bc_resize e) pv v {{ r,
         ∃ code, ⌜val_to_Z r i32 = Some code⌝ ∗
           if bool_decide (code < 0) then ip_error e view pv Φ else ip_fill e view pv n Φ }})%I.

  Lemma ip_measured e view pv p n ys C S Φ :
    reads_size S (call_ptr (bc_size e) p) (Z.of_nat n) -∗
    pointer_word pv p -∗ S -∗ ip_span e view ys C -∗
    (pointer_word pv p -∗ S -∗ ip_span e view ys C -∗
      ip_operation e view pv n (length ys) Φ) -∗ ip_ready e view pv Φ.
  Proof.
    iIntros "Hsize Hp HS (%src & [Hlen Hdata] & Hclose) Hnext".
    iExists p, n, (length ys), S. iFrame. iIntros "Hp HS".
    rewrite /ip_operation. case_bool_decide.
    - iIntros "Hlen". iApply ("Hnext" with "Hp HS"). iExists src. by iFrame.
    - iIntros (v Hv) "Hlen". iApply ("Hnext" with "Hp HS [Hlen Hdata Hclose] []"); last done.
      iExists src. by iFrame.
  Qed.

  (* The first count and type test, acquisition and saved size read all
     run on the input record. The remaining operation receives the
     complete record back, so a moving allocator can consume it. *)
  Lemma wp_ip_private api e a get_size pv p q flags xs ys C Φ :
    ip_entries api e a get_size -∗
    pointer_word pv p -∗ bc_result token (br_new a) p xs -∗
    type_flags (bn_type (br_new a)) flags -∗ ip_input e q ys C -∗
    (∀ view, pointer_word pv p -∗ bc_result token (br_new a) p xs -∗
      type_flags (bn_type (br_new a)) flags -∗ ip_span e view ys C -∗
      ip_operation e view pv (length xs) (length ys) Φ) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "#Hcode Hp [(Hticket & (Htype & Hlo & Hhi & Hsize) & Hhash & Hend) Hdata]
      Hflags [Hq Hget] Hnext".
    iPoseProof (ip_exact _ _ _ _ p flags with "Hcode") as "#Hexact".
    iDestruct "Hcode" as "(%Hlinks & Hapi & _ & Hcount & Hresize)".
    destruct Hlinks as (_ & Hlen & _ & Hct).
    iEval (rewrite -Hct) in "Hcount".
    iApply (wp_PyBytes_Concat_in_place with "Hapi Hcount Hexact Hp Hq Hlo Hhi [$Htype $Hflags]").
    iIntros (view) "Hp Hlo Hhi [Htype Hflags] Hview".
    iApply ("Hget" with "Hview"). iIntros "Hspan".
    iDestruct (br_reads _ _ _ p (bn_type (br_new a)) (Z.of_nat (length xs))
      with "Hresize") as "[_ Hread]".
    iEval (rewrite -Hlen) in "Hread".
    iApply (ip_measured with "Hread Hp Hsize Hspan").
    iIntros "Hp Hsize Hspan". iApply ("Hnext" with "Hp [-Hflags Hspan] Hflags Hspan").
    rewrite /bc_result /bytes_record /written_header. by iFrame.
  Qed.
End Private.
