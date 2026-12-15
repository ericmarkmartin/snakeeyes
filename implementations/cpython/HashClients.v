From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number HashInteger MethodHash HashOverride.
From SnakeEyes.CAPI Require Import Unary Number.
From SnakeEyes.CPython Require Import SizeDispatch HashCode HashFailure HashDispatch HashProfile.
From SnakeEyes.Examples.Number Require Import Code Proof Hashes.

Section Diagnostic.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable missing : O -> W -> E -> W -> Prop.

  Lemma wp_cpython_unhashable_client client api diagnostic get p x w :
    fntbl_entry client (impl_client_unhashable api) -∗
    fntbl_entry api (hash_failure_body diagnostic get) -∗ fntbl_entry get impl_Py_TYPE -∗
    hash_format_call runtime receiver missing diagnostic None -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ unhashable_post runtime receiver missing p x w }}.
  Proof.
    iIntros "Hclient Hapi Hget Hformat Hp Hw".
    iPoseProof (wp_PyObject_HashNotImplemented with "Hapi Hget Hformat") as "#Hmiss".
    by iApply (wp_unhashable_client with "Hclient Hmiss Hp Hw").
  Qed.

  (* A known disabled slot needs no assumptions on callbacks or type
     initialization. Its indirect call executes the C diagnostic itself. *)
  Lemma wp_disabled_hash_client client api env diagnostic target p t x w :
    fntbl_entry client (impl_client_hash api) -∗ hash_code api env -∗
    fntbl_entry (fn_loc target) (hash_failure_body diagnostic (hash_get_type env)) -∗
    hash_format_call runtime receiver missing diagnostic None -∗
    object_type p t -∗ hash_word t (Some target) -∗
    (object_type p t -∗ hash_word t (Some target) -∗ receiver p x ∗ runtime w None) -∗
    WP call_ptr client p {{ unhashable_post runtime receiver missing p x w }}.
  Proof.
    iIntros "Hclient #Hcode Herror Hformat Htype Hhash Hclose".
    iPoseProof "Hcode" as "(_ & #Hget & _)".
    iApply (wp_forward_ptr with "Hclient").
    iApply (wp_hash_dispatch _ _ _ _ _ false with "Hcode Htype Hhash").
    iIntros "Htype Hhash". iDestruct ("Hclose" with "Htype Hhash") as "[Hp Hw]".
    by iApply (wp_unhashable_at with "Herror Hget Hformat Hp Hw").
  Qed.
End Diagnostic.

Section Cases.
  Context `{!refinedcG Σ}.
  Variable runtime : hash_world -> option hash_failure -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Variable locate : hash_slot unit -> addr.
  Variable describes : hash_world -> nat -> loc -> Prop.
  Local Notation profile := (example domain64).

  Theorem wp_cpython_hash_case mode client api env diagnostic p :
    fntbl_entry client (impl_client_hash api) -∗
    hash_implementation locate env diagnostic api -∗
    hash_representation profile runtime receiver locate describes env diagnostic -∗
    hash_dependencies profile runtime receiver locate describes env -∗
    receiver p 4%nat -∗ runtime (start mode) None -∗
    WP call_ptr client p {{ v, receiver p 4%nat ∗
      ⌜val_to_Z v ssize_t = Some (encode_result hash_Z (-1) (final_result domain64 mode)).1⌝ ∗
      runtime (final_world (maximum:=max_int ssize_t) mode)
        (encode_result hash_Z (-1) (final_result domain64 mode)).2 }}.
  Proof.
    iIntros "Hclient Himpl Hrepr Hdeps Hp Hw".
    iDestruct (wp_profile_hash with "Himpl Hrepr Hdeps") as "[Hapi _]".
    by iApply (wp_hash_case with "Hclient Hapi Hp Hw").
  Qed.
End Cases.
