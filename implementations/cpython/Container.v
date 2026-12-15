From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Length ContainerSize.
From SnakeEyes.CAPI Require Import Unary ContainerSize.
From SnakeEyes.Examples.Length Require Import Code Proof.
From SnakeEyes.CPython Require Import ContainerCode Payload FeatureSizes SetSize.

Record payload_symbols := {
  payload_type : loc;
  payload_feature : loc;
  payload_exact : loc;
  payload_subtype : loc;
  set_type : loc;
  frozen_type : loc;
  size_fn : loc;
  list_fn : loc;
  bytearray_fn : loc;
  unicode_fn : loc;
  set_fn : loc;
  (* The following names occur only in the unreachable error blocks. *)
  filename : container_kind -> loc;
  bad_call : loc;
  bad_argument : loc;
  type_error : loc;
  bytes_format : loc;
  format_error : loc;
}.

Definition container_body env kind :=
  let get := payload_type env in
  let test := payload_feature env in
  let file := filename env kind in
  match kind with
  | ListItems => impl_PyList_Size file (list_fn env) test get (bad_call env)
  | TupleItems => impl_PyTuple_Size file test (size_fn env) get (bad_call env)
  | BytesOctets => impl_PyBytes_Size (type_error env) (bytes_format env) (format_error env)
      test (size_fn env) get
  | UnicodePoints => impl_PyUnicode_GetLength (bad_argument env) test (unicode_fn env) get
  | DictEntries => impl_PyDict_Size file test get (bad_call env)
  | SetEntries => impl_PySet_Size (frozen_type env) (set_type env) file (payload_subtype env)
      (payload_exact env) get (bad_call env) (set_fn env)
  | ByteArrayOctets => impl_PyByteArray_Size (bytearray_fn env)
  end.

Definition container_client kind :=
  match kind with
  | ListItems => impl_client_list_size
  | TupleItems => impl_client_tuple_size
  | BytesOctets => impl_client_bytes_size
  | UnicodePoints => impl_client_unicode_size
  | DictEntries => impl_client_dict_size
  | SetEntries => impl_client_set_size
  | ByteArrayOctets => impl_client_bytearray_size
  end.

Section Containers.
  Context `{!refinedcG Σ}.

  Definition payload_fields env kind p n : iProp Σ :=
    match kind with
    | ListItems => has_feature p 25 ∗ var_size p n
    | TupleItems => has_feature p 26 ∗ var_size p n
    | BytesOctets => has_feature p 27 ∗ var_size p n
    | UnicodePoints => has_feature p 28 ∗ unicode_length p n
    | DictEntries => has_feature p 29 ∗ dict_size p n
    | SetEntries =>
        set_family p (set_type env) (frozen_type env) (payload_subtype env) ∗ set_size p n
    | ByteArrayOctets => var_size p n
    end%I.

  Definition payload_helpers env kind : iProp Σ :=
    let get := fntbl_entry (payload_type env) impl_Py_TYPE in
    let test := fntbl_entry (payload_feature env) impl_PyType_HasFeature in
    let size := fntbl_entry (size_fn env) impl_Py_SIZE in
    match kind with
    | ListItems => get ∗ test ∗ size ∗ fntbl_entry (list_fn env) (impl_PyList_GET_SIZE (size_fn env))
    | TupleItems | BytesOctets => get ∗ test ∗ size
    | UnicodePoints => get ∗ test ∗ fntbl_entry (unicode_fn env) impl_PyUnicode_GET_LENGTH
    | DictEntries => get ∗ test
    | SetEntries =>
        get ∗ fntbl_entry (payload_exact env) (impl_Py_IS_TYPE (payload_type env)) ∗
        fntbl_entry (set_fn env) impl_set_len
    | ByteArrayOctets => size ∗ fntbl_entry (bytearray_fn env) (impl_PyByteArray_GET_SIZE (size_fn env))
    end%I.

  Global Instance payload_helpers_persistent env kind : Persistent (payload_helpers env kind).
  Proof. destruct kind; apply _. Qed.

  Lemma read_container_size env kind api p n :
    payload_helpers env kind -∗ fntbl_entry api (container_body env kind) -∗
    reads_size (payload_fields env kind p n) (call_ptr api p) n.
  Proof.
    destruct kind.
    - iIntros "(Hget & Htest & Hsize & Hcache) Hfn".
      by iApply (read_PyList_Size with "Hget Htest Hsize Hcache Hfn").
    - iIntros "(Hget & Htest & Hsize) Hfn".
      by iApply (read_PyTuple_Size with "Hget Htest Hsize Hfn").
    - iIntros "(Hget & Htest & Hsize) Hfn".
      by iApply (read_PyBytes_Size with "Hget Htest Hsize Hfn").
    - iIntros "(Hget & Htest & Hsize) Hfn".
      by iApply (read_PyUnicode_GetLength with "Hget Htest Hsize Hfn").
    - iIntros "(Hget & Htest) Hfn". by iApply (read_PyDict_Size with "Hget Htest Hfn").
    - iIntros "(Hget & Hexact & Hsize) Hfn".
      by iApply (read_PySet_Size with "Hget Hexact Hsize Hfn").
    - iIntros "(Hsize & Hcache) Hfn".
      by iApply (read_PyByteArray_Size with "Hsize Hcache Hfn").
  Qed.

  Context {W O E : Type}.
  Variable view : container_view W O (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition payload_heap env kind : iProp Σ :=
    (□ ∀ p o w n, ⌜view kind w o = Some n⌝ -∗ receiver p o -∗ runtime w None -∗
      let fields := payload_fields env kind p (length_Z n) in
      fields ∗ (fields -∗ receiver p o ∗ runtime w None))%I.

  Lemma wp_container_export env kind api :
    payload_heap env kind -∗ payload_helpers env kind -∗
    fntbl_entry api (container_body env kind) -∗
    container_size_spec view runtime receiver kind api.
  Proof.
    iIntros "#Hheap #Hhelpers #Hfn !>" (p o w n Hview) "Hp Hw".
    iDestruct ("Hheap" $! p o w n with "[] Hp Hw") as "[Hfields Hclose]"; first done.
    iPoseProof (read_container_size _ _ _ p (length_Z n) with "Hhelpers Hfn") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros (v Hv) "Hfields".
    iSplit; first done. by iApply "Hclose".
  Qed.

  Corollary wp_linked_container env kind api client :
    payload_heap env kind -∗ payload_helpers env kind -∗
    fntbl_entry api (container_body env kind) -∗
    fntbl_entry client (container_client kind api) -∗
    container_size_spec view runtime receiver kind client.
  Proof.
    iIntros "Hheap Hhelpers Hfn #Hclient".
    iPoseProof (wp_container_export with "Hheap Hhelpers Hfn") as "#Hapi".
    iIntros "!>" (p o w n Hview) "Hp Hw".
    iApply (wp_container_client _ _ _ kind client api p o w n Hview with "[] Hapi Hp Hw").
    by destruct kind.
  Qed.
End Containers.
