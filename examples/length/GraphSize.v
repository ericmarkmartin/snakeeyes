From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length ContainerSize Indexed
  SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphIndex GraphSlot
  GraphSigned SignedScript GraphCollectionExample GraphSize.
From SnakeEyes.Iris Require Import GraphListExample GraphSignedExample GraphSizeExample.
From SnakeEyes.CAPI Require Import Size Unary ContainerSize Array Reference.
From SnakeEyes.Examples.Length Require Import Code Proof.

Local Notation maximum := (max_int ssize_t).

Section Clients.
  Context `{Countable Id, !refinedcG Σ}.
  Variable cfg : collection_config Id.
  Local Notation state := (queue_state Id).
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Local Notation fields := (sizes cfg maximum).

  (* Direct size asks for an initialized row of the appropriate kind.
     It makes no assumption about the selected protocol slots. *)
  Lemma wp_direct k client api p x w xs :
    contents (storage cfg) k w x = Some xs ->
    Z.of_nat (length xs) <= maximum ->
    fntbl_entry client (match k with
      | ListPayload => impl_client_list_size api
      | TuplePayload => impl_client_tuple_size api
      end) -∗
    container_size_spec fields runtime receiver (container k) api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (Z.of_nat (length xs))⌝ ∗
      receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hrow Hfits) "Hclient Hapi Hp Hw".
    destruct (sizes_complete cfg maximum k w x xs Hrow Hfits) as (n & Hn & <-).
    destruct k; iApply (wp_container_client fields runtime receiver
      _ client api p x w n Hn with "Hclient Hapi Hp Hw").
  Qed.

  Variable sq : sequence_model state Id Id maximum.
  Variable has_mapping : state -> Id -> bool.
  Variable mapping_count : Id -> effect state (length_value maximum) Id.
  Local Notation lookup := (GraphSize.lookup cfg maximum sq has_mapping).
  Local Notation invoke := (GraphSize.invoke cfg maximum sq mapping_count).
  Local Notation size := (GraphSize.size cfg maximum sq has_mapping mapping_count).

  Lemma wp_selected protocol alias client api p x w answer last :
    effect_at (size protocol x) w answer last ->
    fntbl_entry client (Proof.length_client protocol alias api) -∗
    size_spec (lookup protocol) (unavailable cfg protocol) invoke runtime receiver api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (encode_result length_Z (-1) answer).1⌝ ∗
      receiver p x ∗ runtime last (pending answer) }}.
  Proof.
    iIntros (Hdone) "Hclient Hapi Hp Hw".
    iPoseProof (wp_protocol_size (GraphSize.sequence cfg maximum sq) (GraphSize.mapping cfg has_mapping)
      (unavailable cfg) invoke runtime receiver protocol alias client api p x w
      with "Hclient Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r err after Hv Hrun) "[$ Hw]".
    destruct Hrun as (out & Hstep & Hencode).
    destruct (proj1 (Hdone _ _) Hstep) as [-> ->].
    destruct answer; injection Hencode as <- <-; by iFrame.
  Qed.

  (* Built-in lists and tuples are measured directly by all protocols.
     No premise is needed about the fallback handlers. *)
  Lemma wp_exact protocol alias client api p x w k h xs :
    GraphSlot.view cfg w x = Some (k,h,xs) ->
    Z.of_nat (length xs) <= maximum ->
    fntbl_entry client (Proof.length_client protocol alias api) -∗
    size_spec (lookup protocol) (unavailable cfg protocol) invoke runtime receiver api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (Z.of_nat (length xs))⌝ ∗
      receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hview Hfits) "Hclient Hapi Hp Hw".
    have Hstep := builtin cfg maximum sq has_mapping mapping_count protocol w x k h xs Hview.
    destruct (count_fits cfg maximum xs Hfits) as (n & Hn & <-). rewrite Hn in Hstep.
    iApply (wp_selected protocol alias client api p x w (Returned n) w Hstep
      with "Hclient Hapi Hp Hw").
  Qed.

  (* The next call asks for the third stored item, irrespective of the
     count returned by the method. A hit yields a borrow in that world. *)
  Variable reserve : index_reserve cfg.
  Variable owned : loc -> Id -> iProp Σ.
  Variable live : state -> Id -> Prop.
  Variable address : state -> Id -> loc.
  Local Notation first := (size ObjectSize).
  Local Notation spec :=
    (size_spec (lookup ObjectSize) (unavailable cfg ObjectSize) invoke runtime receiver).
  Local Notation getter :=
    (array_read_spec (storage cfg) runtime receiver owned live address ListBorrow).

  Lemma wp_then_item client api get p x w n after xs :
    effect_at (first x) w (Returned n) after ->
    contents (storage cfg) ListPayload after x = Some xs ->
    fntbl_entry client (impl_client_item_after_len get api) -∗
    spec api -∗ getter get -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      ⌜borrowed live address after (at_index xs 2) v⌝ ∗
      runtime after (pending (tuple_answer (index_id reserve) (at_index xs 2))) }}.
  Proof.
    iIntros (Hdone Hrow) "Hclient Hapi Hget Hp Hw".
    have Hvalid : ∀ m mid, first x w (Returned m) mid ->
        is_Some (contents (storage cfg) ListPayload mid x).
    { intros m mid Hstep. apply Hdone in Hstep as [_ ->]. by exists xs. }
    iPoseProof (wp_item_after_len (lookup ObjectSize) (unavailable cfg ObjectSize)
      invoke runtime receiver owned live address (storage cfg) client api get p x w Hvalid
      with "Hclient Hapi Hget Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out mid Hfirst) "H".
    destruct (proj1 (Hdone _ _) Hfirst) as [-> ->].
    iDestruct "H" as (ys Hys) "[$ H]". rewrite Hrow in Hys. injection Hys as <-.
    iDestruct "H" as (item last Hitem) "H".
    apply (GraphIndex.read_exact cfg reserve) in Hitem as [-> ->].
    by destruct (at_index xs 2); iDestruct "H" as "($ & _ & $)".
  Qed.

  Lemma wp_then_item_stopped client api get p x w e after :
    effect_at (first x) w (Raised e) after ->
    fntbl_entry client (impl_client_item_after_len get api) -∗
    spec api -∗ getter get -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗
      receiver p x ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hdone) "Hclient Hapi Hget Hp Hw".
    have Hvalid : ∀ n mid, first x w (Returned n) mid ->
        is_Some (contents (storage cfg) ListPayload mid x).
    { intros n mid Hstep. apply Hdone in Hstep as [He _]. discriminate. }
    iPoseProof (wp_item_after_len (lookup ObjectSize) (unavailable cfg ObjectSize)
      invoke runtime receiver owned live address (storage cfg) client api get p x w Hvalid
      with "Hclient Hapi Hget Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out mid Hfirst) "H".
    destruct (proj1 (Hdone _ _) Hfirst) as [-> ->]. done.
  Qed.
End Clients.

Section Reversing.
  Context `{!refinedcG Σ}.
  Local Notation state := (queue_state nat).
  Variable runtime : state -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable live : state -> nat -> Prop.
  Variable address : state -> nat -> loc.
  Local Notation sq := (SignedScript.callbacks config bounds maximum).
  Local Notation lookup := (GraphSize.lookup config maximum sq (has_seq_length sq)).
  Local Notation invoke := (GraphSize.invoke config maximum sq (Runtime.Indexed.seq_length sq)).
  Local Notation spec protocol :=
    (size_spec (lookup protocol) (unavailable config protocol) invoke runtime receiver).

  Lemma wp_reverse protocol alias client api p :
    fntbl_entry client (Proof.length_client protocol alias api) -∗
    spec protocol api -∗ receiver p 8%nat -∗ runtime before None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 3⌝ ∗
      receiver p 8%nat ∗ runtime flipped None }}.
  Proof.
    iIntros "Hclient Hapi Hp Hw".
    have Hstep := reverse_at maximum protocol.
    destruct (count_fits config maximum sample ltac:(done)) as (n & Hn & Hlen).
    rewrite Hn in Hstep. change (length_Z n = 3) in Hlen. rewrite -Hlen.
    iApply (wp_selected config runtime receiver sq (has_seq_length sq) (Runtime.Indexed.seq_length sq)
      protocol alias client api p 8%nat before (Returned n) flipped Hstep
      with "Hclient Hapi Hp Hw").
  Qed.

  (* The original third item was 4. The callback replaces it with 5. *)
  Lemma wp_reversed_item client api get p :
    fntbl_entry client (impl_client_item_after_len get api) -∗
    spec ObjectSize api -∗
    array_read_spec (storage config) runtime receiver owned live address ListBorrow get -∗
    receiver p 8%nat -∗ runtime before None -∗
    WP call_ptr client p {{ v, receiver p 8%nat ∗
      ⌜borrowed live address flipped (Some 5%nat) v⌝ ∗ runtime flipped None }}.
  Proof.
    iIntros "Hclient Hapi Hget Hp Hw".
    have Hstep := reverse_at maximum ObjectSize.
    destruct (count_fits config maximum sample ltac:(done)) as (n & Hn & _).
    rewrite Hn in Hstep.
    iApply (wp_then_item config runtime receiver sq (has_seq_length sq) (Runtime.Indexed.seq_length sq)
      bounds owned live address client api get p 8%nat before n flipped [4%nat;5%nat;5%nat]
      Hstep eq_refl with "Hclient Hapi Hget Hp Hw").
  Qed.
End Reversing.
