From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length ContainerSize.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Size.
From SnakeEyes.Examples.Length Require Import Code Proof.
From SnakeEyes.CPython Require Import SizeDispatch ContainerCode Payload Container.

Local Open Scope string_scope.

Definition builtin_body env kind :=
  match kind with
  | ListItems => impl_list_length (list_fn env)
  | TupleItems => impl_tuplelength (size_fn env)
  | BytesOctets => impl_bytes_length (size_fn env)
  | UnicodePoints => impl_unicode_length (unicode_fn env)
  | DictEntries => impl_dict_length
  | SetEntries => impl_set_len
  | ByteArrayOctets => impl_bytearray_length (size_fn env)
  end.

Section Builtins.
  Context `{!refinedcG Σ}.

  Definition builtin_fields kind p n : iProp Σ :=
    match kind with
    | ListItems | TupleItems | BytesOctets | ByteArrayOctets => var_size p n
    | UnicodePoints => unicode_length p n
    | DictEntries => dict_size p n
    | SetEntries => set_size p n
    end.

  Definition builtin_helpers env kind : iProp Σ :=
    let size := fntbl_entry (size_fn env) impl_Py_SIZE in
    match kind with
    | ListItems => size ∗ fntbl_entry (list_fn env) (impl_PyList_GET_SIZE (size_fn env))
    | TupleItems | BytesOctets | ByteArrayOctets => size
    | UnicodePoints => fntbl_entry (unicode_fn env) impl_PyUnicode_GET_LENGTH
    | DictEntries | SetEntries => True
    end%I.

  Global Instance builtin_helpers_persistent env kind : Persistent (builtin_helpers env kind).
  Proof. destruct kind; apply _. Qed.

  Definition forwarded_size arg (size : loc) :=
    unary_function arg (Return (Call (Val size)
      [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} arg) ]))%E.

  Lemma read_forwarded_size arg api size p n P :
    fntbl_entry api (forwarded_size arg size) -∗ reads_size P (call_ptr size p) n -∗
    reads_size P (call_ptr api p) n.
  Proof.
    iIntros "#Hfn #Hread !>" (Φ) "HP HΦ".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /= bool_decide_true; last done. wps_bind.
    iPoseProof (read_size_call a p _ _ _ Ha with "Hread") as "#Hcall".
    iApply ("Hcall" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
    iApply wps_return. iSplitL "Ha"; first by iApply (Stack.forget_pointer with "Ha").
    by iApply ("HΦ" with "[] HP").
  Qed.

  Lemma read_builtin_length env kind api p n :
    builtin_helpers env kind -∗ fntbl_entry api (builtin_body env kind) -∗
    reads_size (builtin_fields kind p n) (call_ptr api p) n.
  Proof.
    destruct kind.
    - iIntros "[Hsize Hlist] Hfn".
      iApply (read_forwarded_size "a" with "Hfn").
      by iApply (read_cached_size false with "Hsize Hlist").
    - iIntros "Hsize Hfn". iApply (read_forwarded_size "a" with "Hfn").
      by iApply (read_Py_SIZE with "Hsize").
    - iIntros "Hsize Hfn". iApply (read_forwarded_size "a" with "Hfn").
      by iApply (read_Py_SIZE with "Hsize").
    - iIntros "Hsize Hfn". iApply (read_forwarded_size "self" with "Hfn").
      by iApply (read_PyUnicode_GET_LENGTH with "Hsize").
    - iIntros "_ Hfn".
      iApply (read_payload_field _ "self" struct_dictionary "ma_used" true with "Hfn").
      by eexists.
    - iIntros "_ Hfn". by iApply (read_set_len with "Hfn").
    - iIntros "Hsize Hfn". iApply (read_forwarded_size "self" with "Hfn").
      by iApply (read_Py_SIZE with "Hsize").
  Qed.
End Builtins.

Section Selected.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable view : container_view W O (max_int ssize_t).
  Variable lookup : W -> O -> option container_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  (* A type can override the built-in method. We expose the payload only
     when lookup actually selects this particular built-in implementation. *)
  Definition builtin_heap kind : iProp Σ :=
    (□ ∀ p o w, ⌜lookup w o = Some kind⌝ -∗ receiver p o -∗ runtime w None -∗
      ∃ n, ⌜view kind w o = Some n⌝ ∗ builtin_fields kind p (length_Z n) ∗
        (builtin_fields kind p (length_Z n) -∗ receiver p o ∗ runtime w None))%I.

  Definition builtin_action kind o w (out : api_result (length_value (max_int ssize_t)) E) after :=
    ∃ n, view kind w o = Some n /\ out = Returned n /\ after = w.

  Theorem wp_builtin_slot env kind api :
    builtin_heap kind -∗ builtin_helpers env kind -∗ fntbl_entry api (builtin_body env kind) -∗
    selected_spec runtime receiver lookup (Some kind) (builtin_action kind) (size_binding api).
  Proof.
    iIntros "#Hheap #Hhelpers #Hfn !>" (p o w Hlookup) "Hp Hw".
    iDestruct ("Hheap" with "[] Hp Hw") as (n Hview) "[Hfields Hclose]"; first done.
    iPoseProof (read_builtin_length _ _ _ p (length_Z n) with "Hhelpers Hfn") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros (v Hv) "Hfields".
    iExists (Returned n). iSplit; first done. iExists w.
    iSplit; last by iApply "Hclose". iPureIntro. by exists n.
  Qed.
End Selected.

Section Linked.
  Context `{!refinedcG Σ}.

  Local Lemma expose_method k p t table target :
    method_view k p t table target -∗
    method_access k p target (method_view k p t table target).
  Proof. iIntros "H". iExists t, table. iFrame. eauto. Qed.

  (* The generated client reaches a built-in via sq_length. The code
     entries and concrete fields suffice without a slot contract. *)
  Theorem wp_linked_builtin client api env helpers kind fn p t table n :
    fntbl_entry client (impl_client_length api) -∗ fntbl_entry api (size_body ObjectSize env) -∗
    fntbl_entry (py_type env) SizeCode.impl_Py_TYPE -∗ builtin_helpers helpers kind -∗
    fntbl_entry (fn_loc fn) (builtin_body helpers kind) -∗
    method_view SeqMethods p t table (Some fn) -∗ builtin_fields kind p n -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some n⌝ ∗
       method_view SeqMethods p t table (Some fn) ∗ builtin_fields kind p n }}.
  Proof.
    iIntros "Hclient Hapi Htype Hhelpers Hfn Hview Hfields".
    iPoseProof (read_builtin_length _ _ _ p n with "Hhelpers Hfn") as "#Hread".
    iApply (wp_client_length with "Hclient").
    iPoseProof (expose_method with "Hview") as "Haccess".
    iApply (wp_size_dispatch with "Htype Hapi Haccess"). iIntros "Hview".
    iApply ("Hread" with "Hfields"). iIntros (v Hv) "Hfields".
    iFrame. iSplit; last done. iPureIntro. by exists n.
  Qed.

  (* A dictionary has no sq_length. PyObject_Size must take the mapping
     fallback, where the actual dict_length body loads ma_used. *)
  Theorem wp_linked_dict_length client api env fn p t sq mp n :
    fntbl_entry client (impl_client_length api) -∗ fntbl_entry api (size_body ObjectSize env) -∗
    fntbl_entry (mapping_size env) (size_body MappingSize env) -∗
    fntbl_entry (py_type env) SizeCode.impl_Py_TYPE -∗ fntbl_entry (fn_loc fn) impl_dict_length -∗
    method_view SeqMethods p t sq None -∗ methods MapMethods t mp -∗
    method MapMethods mp (Some fn) -∗ dict_size p n -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some n⌝ ∗
      method_view SeqMethods p t sq None ∗ methods MapMethods t mp ∗
      method MapMethods mp (Some fn) ∗ dict_size p n }}.
  Proof.
    iIntros "Hclient Hapi Hmapping #Htype Hfn Hview Hmp Hslot Hfields".
    iPoseProof (read_payload_field _ "self" struct_dictionary "ma_used" true p n
      ltac:(by eexists) with "Hfn") as "#Hread".
    iApply (wp_client_length with "Hclient").
    iPoseProof (expose_method with "Hview") as "Haccess".
    iApply (wp_size_dispatch with "Htype Hapi Haccess").
    iIntros "[Hobj Hsq]". iApply object_fallback.
    iPoseProof (expose_method MapMethods p t mp (Some fn) with "[$Hobj $Hmp $Hslot]") as "Hview".
    iApply (wp_size_dispatch with "Htype Hmapping Hview").
    iIntros "(Hobj & Hmp & Hslot)". iApply ("Hread" with "Hfields").
    iIntros (v Hv) "Hfields". iFrame. iSplit; last done. iPureIntro. by exists n.
  Qed.
End Linked.
