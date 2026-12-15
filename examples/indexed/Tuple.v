From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed TupleView GraphTuple.
From SnakeEyes.Iris Require Import Ownership Size GraphHandles.
From SnakeEyes.CAPI Require Import Indexed Reference Array Sequence.
From SnakeEyes.Examples.Indexed Require Import Code Proof.

(* C binding of the same pure read profile as Iris.GraphTuple. The
   machine-code entry points retain their ordinary C API assumptions.
   In particular logical IDs do not have to coincide with pointers. *)
Section Tuple.
  Context `{!refinedcG Σ, Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable rest : object_heap Id -> option Id -> iProp Σ.
  Variable receiver owned_ref : loc -> Id -> iProp Σ.
  Variable address : object_heap Id -> Id -> loc.
  Variable exc : Id.
  Local Notation runtime := (graph_runtime id γ id rest).
  Local Notation direct := (tuple_arrays exc).

  Lemma wp_tuple_owned_at client get retain p i n x h q d xs :
    val_to_Z i ssize_t = Some n -> kind d = TupleItems xs ->
    fntbl_entry client (impl_client_tuple_ref get retain) -∗
    array_read_spec direct runtime receiver owned_ref live address TupleBorrow get -∗
    xnewref_spec runtime owned_ref live address retain -∗
    object_fact γ x q d -∗ receiver p x -∗ runtime h None -∗
    WP call_index client p i {{ v, object_fact γ x q d ∗ receiver p x ∗
      new_ref_result runtime owned_ref (tuple_answer exc (at_index xs n)) h v }}.
  Proof.
    iIntros (Hi Hkind) "Hfn Hget Hretain Hd Hp Hw".
    iDestruct (current_fact γ id rest with "Hw Hd") as %Hd.
    have Hxs : read_tuple h x = Some xs by apply read_tuple_exact; exists d.
    iPoseProof (wp_tuple_ref_client runtime receiver owned_ref live address direct
      client get retain p i n x h xs Hi Hxs with "Hfn Hget Hretain Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out after Hread) "Hresult".
    apply tuple_read_exact in Hread as [-> ->]. by iFrame.
  Qed.

  Lemma wp_tuple_negative client get retain p i n x h q d xs :
    val_to_Z i ssize_t = Some n -> n < 0 -> kind d = TupleItems xs ->
    fntbl_entry client (impl_client_tuple_ref get retain) -∗
    array_read_spec direct runtime receiver owned_ref live address TupleBorrow get -∗
    xnewref_spec runtime owned_ref live address retain -∗
    object_fact γ x q d -∗ receiver p x -∗ runtime h None -∗
    WP call_index client p i {{ v, object_fact γ x q d ∗ receiver p x ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime h (Some exc) }}.
  Proof.
    iIntros (Hi Hneg Hkind) "Hfn Hget Hretain Hd Hp Hw".
    iPoseProof (wp_tuple_owned_at client get retain p i n x h q d xs Hi Hkind
      with "Hfn Hget Hretain Hd Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iEval (rewrite /at_index (proj2 (Z.ltb_lt _ _) Hneg)) in "H". iExact "H".
  Qed.

  Variable cls : Id.
  Local Notation sequence := (tuple_sequence (max_int ssize_t) cls exc).

  Lemma wp_tuple_sequence_at client api p i n x h q d xs :
    val_to_Z i ssize_t = Some n -> kind d = TupleItems xs ->
    class_id d = cls -> Z.of_nat (length xs) <= max_int ssize_t ->
    fntbl_entry client (impl_client_sequence_get api) -∗
    sequence_get_spec sequence runtime receiver owned_ref api -∗
    object_fact γ x q d -∗ receiver p x -∗ runtime h None -∗
    WP call_index client p i {{ v, object_fact γ x q d ∗ receiver p x ∗
      new_ref_result runtime owned_ref (tuple_answer exc (at_index xs (tuple_index xs n))) h v }}.
  Proof.
    iIntros (Hi Hkind Hcls Hlen) "Hfn Hget Hd Hp Hw".
    iDestruct (current_fact γ id rest with "Hw Hd") as %Hd.
    have Htuple := exact_tuple_record _ cls h x d xs Hd Hkind Hcls Hlen.
    iPoseProof (wp_sequence_get_client runtime receiver owned_ref sequence
      client api p i n x h Hi with "Hfn Hget Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out after Hread) "Hresult".
    destruct (proj1 (tuple_sequence_exact _ cls exc h x xs n out after Htuple) Hread) as [-> ->].
    by iFrame.
  Qed.

  Lemma wp_tuple_sequence_last client api p i x h q d y :
    val_to_Z i ssize_t = Some (-1) -> kind d = TupleItems [y;y] -> class_id d = cls ->
    fntbl_entry client (impl_client_sequence_get api) -∗
    sequence_get_spec sequence runtime receiver owned_ref api -∗
    object_fact γ x q d -∗ receiver p x -∗ runtime h None -∗
    WP call_index client p i {{ v, object_fact γ x q d ∗ receiver p x ∗
      optional_ref owned_ref (Some y) v ∗ runtime h None }}.
  Proof.
    iIntros (Hi Hkind Hcls) "Hfn Hget Hd Hp Hw".
    iApply (wp_tuple_sequence_at client api p i (-1) x h q d [y;y] Hi Hkind Hcls
      with "Hfn Hget Hd Hp Hw"). done.
  Qed.
End Tuple.

(* The direct client also supports an implementation which creates a
   fresh exception or runs callbacks on failure. Recover its precise
   failure relation without assuming that the heap stays unchanged. *)
Section ArbitraryFailure.
  Context `{!refinedcG Σ, Countable Id}.
  Context {W E : Type}.
  Variable heap : W -> object_heap Id.
  Variable model : array_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> Id -> iProp Σ.
  Variable address : W -> Id -> loc.
  Local Notation alive := (λ w, live (heap w)).

  Lemma wp_tuple_negative_effect client get retain p i n x w xs :
    val_to_Z i ssize_t = Some n -> n < 0 -> contents model TuplePayload w x = Some xs ->
    fntbl_entry client (impl_client_tuple_ref get retain) -∗
    array_read_spec model runtime receiver owned_ref alive address TupleBorrow get -∗
    xnewref_spec runtime owned_ref alive address retain -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, ⌜index_failure model OutOfBounds w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hi Hneg Hxs) "Hfn Hget Hretain Hp Hw".
    iPoseProof (wp_tuple_ref_client runtime receiver owned_ref alive address model
      client get retain p i n x w xs Hi Hxs with "Hfn Hget Hretain Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hread) "Hresult".
    destruct Hread as [y Hy|e after _ Hfailure].
    - rewrite /at_index (proj2 (Z.ltb_lt _ _) Hneg) in Hy. discriminate.
    - iDestruct "Hresult" as "[$ Hw]". iExists e, after. by iFrame.
  Qed.
End ArbitraryFailure.
