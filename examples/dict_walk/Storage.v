From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictWalk DictStorage IdentityTable
  DictStorageUpdate GraphCursor.
From SnakeEyes.CAPI Require Import Unary Binary Ssize Reference DictWalk.
From SnakeEyes.Examples.DictWalk Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ, Countable Id}.
  Local Notation state := (dictionary_world Id).
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : state -> Id -> loc.
  Local Notation live_at := (λ w : state, live (sequence_heap (sequence_part w))).
  Variable model : walk_model state Id Id.
  Hypothesis physical : forall w x, positions model w x = stored_cells w x.
  Local Notation walk := (dict_next_spec model runtime receiver live_at address).

  Lemma wp_count_cells client next p x w err xs :
    stored_cells w x = Some xs -> Z.of_nat (length xs) <= max_int ssize_t ->
    fntbl_entry client (impl_client_entry_count next) -∗ walk next -∗
    receiver p x -∗ runtime w err -∗
    WP call_ptr client p {{ r, ⌜val_to_Z r ssize_t = Some (Z.of_nat (length (live_entries xs)))⌝ ∗
      receiver p x ∗ runtime w err }}.
  Proof.
    intros Hxs Hlen. exact (wp_entry_count model runtime receiver live_at address client next
      p x w err xs (eq_trans (physical w x) Hxs) Hlen).
  Qed.

  Lemma wp_promote client next retain p pos x w err xs i j key item :
    stored_cells w x = Some xs -> Z.of_nat (length xs) <= max_int ssize_t ->
    dict_next xs i = Some (j,(key,item)) ->
    fntbl_entry client (impl_client_next_value next retain) -∗ walk next -∗
    xnewref_spec runtime owned live_at address retain -∗
    receiver p x -∗ runtime w err -∗ number pos i -∗
    WP call_pair client p pos {{ r, receiver p x ∗ runtime w err ∗
      number pos j ∗ optional_ref owned (Some item) r }}.
  Proof.
    iIntros (Hxs Hlen Hhit) "Hfn Hnext Href Hp Hw Hi".
    iPoseProof (wp_next_value model runtime receiver owned live_at address
      client next retain p pos x w err xs i (eq_trans (physical w x) Hxs) Hlen
      with "Hfn Hnext Href Hp Hw Hi") as "H".
    by iEval (rewrite /next_value_post Hhit) in "H".
  Qed.

  (* The previous world fixes the position and old value. A successful
     replacement at the next key can reuse that position. The C caller
     receives a strong reference to the new value. *)
  Lemma wp_replaced client next retain p pos x w err xs i j key old item :
    stored_cells w x = Some xs -> Z.of_nat (length xs) <= max_int ssize_t ->
    unique xs -> dict_next xs i = Some (j,(key,old)) ->
    let after := result_world w x key (Some item) in
    fntbl_entry client (impl_client_next_value next retain) -∗ walk next -∗
    xnewref_spec runtime owned live_at address retain -∗
    receiver p x -∗ runtime after err -∗ number pos i -∗
    WP call_pair client p pos {{ r, receiver p x ∗ runtime after err ∗
      number pos j ∗ optional_ref owned (Some item) r }}.
  Proof.
    intros Hxs Hlen Hunique Hhit after.
    pose proof (updated_at_cursor xs key old item i j Hunique Hhit) as [Hsize Hnew].
    exact (wp_promote client next retain p pos x after err _ i j key item
      (changed_slots w x xs key item Hxs) ltac:(by rewrite Hsize) Hnew).
  Qed.

  Lemma wp_exhausted client next retain p pos x w err xs i :
    stored_cells w x = Some xs -> Z.of_nat (length xs) <= max_int ssize_t ->
    dict_next xs i = None ->
    fntbl_entry client (impl_client_next_value next retain) -∗ walk next -∗
    xnewref_spec runtime owned live_at address retain -∗
    receiver p x -∗ runtime w err -∗ number pos i -∗
    WP call_pair client p pos {{ r, receiver p x ∗ runtime w err ∗
      number pos i ∗ ⌜val_to_loc r = Some NULL_loc⌝ }}.
  Proof.
    iIntros (Hxs Hlen Hmiss) "Hfn Hnext Href Hp Hw Hi".
    iPoseProof (wp_next_value model runtime receiver owned live_at address
      client next retain p pos x w err xs i (eq_trans (physical w x) Hxs) Hlen
      with "Hfn Hnext Href Hp Hw Hi") as "H".
    by iEval (rewrite /next_value_post Hmiss) in "H".
  Qed.
End Clients.
