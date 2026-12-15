From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Integer Number HashInteger MethodHash HashOverride.
From SnakeEyes.CAPI Require Import Unary Number.
From SnakeEyes.Examples.Number Require Import Code Proof.

Section Hashes.
  Context `{!refinedcG Σ}.
  Variable runtime : hash_world -> option hash_failure -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Variable domain : hash_domain (max_int ssize_t).
  Local Notation profile := (example domain).

  Lemma wp_hash_case mode client api p :
    fntbl_entry client (impl_client_hash api) -∗
    hash_spec runtime receiver (resolve_hash profile) (disabled profile) (invoke_hash profile) api -∗
    receiver p 4%nat -∗ runtime (start mode) None -∗
    WP call_ptr client p {{ v, receiver p 4%nat ∗
      ⌜val_to_Z v ssize_t = Some (encode_result hash_Z (-1) (final_result domain mode)).1⌝ ∗
      runtime (final_world (maximum:=max_int ssize_t) mode)
        (encode_result hash_Z (-1) (final_result domain mode)).2 }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_hash_client _ _ _ _ _ client api p 4%nat (start mode)
      with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hanswer".
    apply (hash_example domain mode) in Hstep as [-> ->].
    by destruct (final_result domain mode).
  Qed.

  Corollary wp_fitting_hash n client api p :
    -(max_int ssize_t + 1) <= n <= max_int ssize_t ->
    fntbl_entry client (impl_client_hash api) -∗
    hash_spec runtime receiver (resolve_hash profile) (disabled profile) (invoke_hash profile) api -∗
    receiver p 4%nat -∗ runtime (start (Callback n)) None -∗
    WP call_ptr client p {{ v, receiver p 4%nat ∗ ⌜val_to_Z v ssize_t = Some (reserve_error n)⌝ ∗
      runtime (emit (dropped (Callback n)) DropAnswer) None }}.
  Proof.
    iIntros (Hbounds) "Hfn Hapi Hp Hw".
    iPoseProof (wp_hash_case (Callback n) client api p with "Hfn Hapi Hp Hw") as "H".
    destruct (Integer.as_ssize_fits _ _ Hbounds) as (size & Hsize & _).
    iApply (wp_wand with "H"). iIntros (v) "[$ [%Hv Hw]]".
    iEval (rewrite /final_world /integer_world Hsize) in "Hw". iFrame "Hw".
    iPureIntro. by rewrite -(callback_fits domain n Hbounds).
  Qed.

  Corollary wp_oversized_hash n client api p :
    ~ (-(max_int ssize_t + 1) <= n <= max_int ssize_t) ->
    fntbl_entry client (impl_client_hash api) -∗
    hash_spec runtime receiver (resolve_hash profile) (disabled profile) (invoke_hash profile) api -∗
    receiver p 4%nat -∗ runtime (start (Callback n)) None -∗
    WP call_ptr client p {{ v, receiver p 4%nat ∗
      ⌜val_to_Z v ssize_t = Some (reserve_error (signed_residue domain n))⌝ ∗
      runtime (emit (emit (emit (dropped (Callback n)) CastError) ClearCast) DropAnswer) None }}.
  Proof.
    iIntros (Hbounds) "Hfn Hapi Hp Hw".
    iPoseProof (wp_hash_case (Callback n) client api p with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [%Hv Hw]]".
    iEval (rewrite /final_world /integer_world (Integer.as_ssize_overflow _ _ Hbounds)) in "Hw".
    iFrame "Hw". iPureIntro. by rewrite -(callback_large domain n Hbounds).
  Qed.
End Hashes.


Section LP64.
  Context `{!refinedcG Σ}.
  Variable runtime : hash_world -> option hash_failure -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Local Notation profile := (example domain64).

  (* The very same C wrapper preserves 2^61 - 1 for a Python callback
     while direct integer hashing reduces it to zero. *)
  Lemma wp_modulus (direct : bool) client api p :
    let n := 2^61 - 1 in
    let mode := if direct then DirectInteger n else Callback n in
    fntbl_entry client (impl_client_hash api) -∗
    hash_spec runtime receiver (resolve_hash profile) (disabled profile) (invoke_hash profile) api -∗
    receiver p 4%nat -∗ runtime (start mode) None -∗
    WP call_ptr client p {{ v, receiver p 4%nat ∗
      ⌜val_to_Z v ssize_t = Some (if direct then 0 else n)⌝ ∗
      runtime (final_world (maximum:=max_int ssize_t) mode) None }}.
  Proof.
    intros n mode. iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_hash_case runtime receiver domain64 mode client api p
      with "Hfn Hapi Hp Hw") as "H".
    by destruct direct.
  Qed.
End LP64.
