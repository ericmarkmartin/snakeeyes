From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Array Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool IndexedCode IndexError
  IndexBounds IndexReadApi UnsignedIndex ListRuntime ListRetain ListReadLoans.

Local Open Scope Z_scope.

Section Reads.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation address := (λ (_ : sequence_world Id) x, ptr x).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation spec := (array_read_spec arrays runtime receiver owned alive address).
  Local Notation post := (array_read_post arrays runtime receiver owned alive address).
  Local Notation errors := (read_errors arrays runtime ListPayload).

  Lemma list_read_promotion access :
    ⊢ read_promotion runtime owned alive address access.
  Proof. destruct access; try done. by iApply list_borrowed_counts. Qed.

  Theorem wp_list_read_nonnegative_guarded access env api p iv items x w i :
    family access = ListPayload -> val_to_Z iv ssize_t = Some i -> 0 ≤ i ->
    contents arrays ListPayload w x = Some items ->
    read_entries access env api -∗ (⌜at_index items i = None⌝ -∗ errors env) -∗
    fntbl_entry (idx_valid env) impl_valid_index -∗
    receiver p x -∗ runtime w None -∗ WP call_index api p iv {{ post access p items x w i }}.
  Proof.
    iIntros (Hfamily Hiv Hi Hitems) "Hfn Herr Hvalid Hp Hw".
    iApply (wp_read_at_loan_guarded arrays runtime receiver owned alive address access env api p iv
      items x w i Hiv ltac:(by rewrite Hfamily) with "Hfn [Herr] [] [] [Hvalid] Hp Hw").
    - by rewrite Hfamily.
    - rewrite Hfamily. by iApply list_read_loans.
    - by iApply list_read_promotion.
    - rewrite Hfamily. by iApply (wp_valid_index_nonnegative with "Hvalid").
  Qed.

  Theorem wp_list_read_nonnegative access env api p iv items x w i :
    family access = ListPayload -> val_to_Z iv ssize_t = Some i -> 0 ≤ i ->
    contents arrays ListPayload w x = Some items ->
    read_entries access env api -∗ errors env -∗ fntbl_entry (idx_valid env) impl_valid_index -∗
    receiver p x -∗ runtime w None -∗ WP call_index api p iv {{ post access p items x w i }}.
  Proof.
    iIntros (Hfamily Hiv Hi Hitems) "Hfn Herr".
    iApply (wp_list_read_nonnegative_guarded access env api p iv items x w i
      Hfamily Hiv Hi Hitems with "Hfn [Herr]").
    by iIntros "_".
  Qed.

  (* A known hit avoids both the signed-to-unsigned extension at negative
     indices and all dependencies on the globals and error setter. *)
  Theorem wp_list_read_nonnegative_hit access env api p iv items x w i y :
    family access = ListPayload -> val_to_Z iv ssize_t = Some i ->
    contents arrays ListPayload w x = Some items -> at_index items i = Some y ->
    read_entries access env api -∗ fntbl_entry (idx_valid env) impl_valid_index -∗
    receiver p x -∗ runtime w None -∗ WP call_index api p iv {{ post access p items x w i }}.
  Proof.
    iIntros (Hfamily Hiv Hitems Hhit) "Hfn".
    have Hi : 0 ≤ i by rewrite /at_index in Hhit;
      destruct (i <? 0) eqn:Hi; [discriminate|by apply Z.ltb_ge].
    iApply (wp_list_read_nonnegative_guarded access env api p iv items x w i
      Hfamily Hiv Hi Hitems with "Hfn []").
    iIntros (Hmiss). congruence.
  Qed.

  Theorem wp_list_read access env api :
    family access = ListPayload ->
    read_entries access env api -∗ errors env -∗
    fntbl_entry (idx_valid env) impl_snakeeyes_unsigned_index -∗ spec access api.
  Proof.
    iIntros (Hfamily) "Hfn Herr Hvalid".
    iApply (wp_read_loan with "Hfn [Herr] [] [] [Hvalid]").
    - by rewrite Hfamily.
    - rewrite Hfamily. by iApply list_read_loans.
    - by iApply list_read_promotion.
    - rewrite Hfamily. by iApply (wp_unsigned_index with "Hvalid").
  Qed.
End Reads.
