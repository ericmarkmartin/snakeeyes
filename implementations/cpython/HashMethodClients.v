From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Methods Number HashInteger MethodHash HashOverride.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import SizeDispatch HashDispatch HashSlotFrame HashSlot HashSlotClients
  MethodLookupFrame MethodLookupModel MethodLookup.
From SnakeEyes.Examples.Number Require Import Code.

Definition hash_lookup_symbols env feature search :=
  LookupSymbols (hs_lookup env) (hs_decref env) (hash_get_type (hs_dispatch env)) feature search.

Section Linked.
  Context `{!refinedcG Σ} {W A S E : Type} `{Countable Id}.
  Variable profile : hash_profile W Id A S E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned descriptor_owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable locate : A -> addr.
  Variable env : hash_symbols.
  Variable feature search : loc.
  Local Notation symbols := (hash_lookup_symbols env feature search).
  Local Notation methods := (hash_methods profile).

  (* The name is the address computed by the seven member selections
     inside slot_tp_hash. The same Py_TYPE and Py_DECREF are used in
     the outer and inner functions. *)
  Definition hash_method_entry target : iProp Σ :=
    (fntbl_entry (fn_loc target) (hash_slot_body env) ∗
     hash_probe_entries profile runtime receiver owned target_owned class env ∗
     lookup_code symbols ∗
     search_entries methods hash_name runtime receiver descriptor_owned symbols
       (hash_name_addr (hs_runtime env)) ∗
     descriptor_entries methods hash_name runtime receiver descriptor_owned target_owned locate symbols)%I.

  Lemma python_slot_from_lookup target :
    hash_method_entry target -∗
    python_slot_entry profile runtime receiver owned target_owned class env target.
  Proof.
    iIntros "($ & $ & Hcode & Hsearch & Hdescriptor)".
    by iApply (wp_lookup_maybe_method with "Hcode Hsearch Hdescriptor").
  Qed.
End Linked.

Section Client.
  Context `{!refinedcG Σ}.
  Variable runtime : hash_world -> option hash_failure -> iProp Σ.
  Variable receiver owned descriptor_owned : loc -> nat -> iProp Σ.
  Variable target_owned : loc -> method_target nat -> iProp Σ.
  Variable class : hash_world -> hash_failure -> loc.
  Variable locate : unit -> addr.
  Local Notation profile := (example domain64).

  Theorem wp_hash_method_case mode client api env feature search target p t :
    hash_lookup profile (start mode) 4%nat = Some PythonHash ->
    fntbl_entry client (impl_client_hash api) -∗ hash_code api (hs_dispatch env) -∗
    hash_method_entry profile runtime receiver owned descriptor_owned target_owned class
      locate env feature search target -∗
    object_type p t -∗ hash_word t (Some target) -∗
    (object_type p t -∗ hash_word t (Some target) -∗
      receiver p 4%nat ∗ runtime (start mode) None) -∗
    WP call_ptr client p {{ v, receiver p 4%nat ∗
      ⌜val_to_Z v ssize_t = Some (encode_result hash_Z (-1) (final_result domain64 mode)).1⌝ ∗
      runtime (final_world (maximum:=max_int ssize_t) mode)
        (encode_result hash_Z (-1) (final_result domain64 mode)).2 }}.
  Proof.
    iIntros (Hmode) "Hclient Hcode Hentry Htype Hhash Hclose".
    iPoseProof (python_slot_from_lookup with "Hentry") as "Hslot".
    by iApply (wp_python_hash_case with "Hclient Hcode Hslot Htype Hhash Hclose").
  Qed.
End Client.
