From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativeReturn NativeCells NativeWrite
  NativeCapacity NativeReserve NativeExtension NativeFraming NativeReclaim NativeFields.

(* Only the properties needed by outer return code are stable when a
   caller saves an answer, calls a read-only helper or frees a frame.
   The saved result bytes may change, and block lifetimes can end. *)
Record return_change (σ τ : state) : Prop := {
  return_table : τ.(st_fntbl) = σ.(st_fntbl);
  return_bounds : ∀ l n, heap_state_loc_in_bounds l n σ.(st_heap) ->
    heap_state_loc_in_bounds l n τ.(st_heap);
  return_free : ∀ p, σ.(st_heap).(hs_heap) !! p = None -> τ.(st_heap).(hs_heap) !! p = None;
  return_fields : keeps_fields σ.(st_heap) τ.(st_heap)
}.

Lemma unchanged_return σ : return_change σ σ.
Proof. constructor; try done. by intros l v. Qed.

Lemma return_trans σ τ υ :
  return_change σ τ -> return_change τ υ -> return_change σ υ.
Proof.
  intros [H1 H2 H3 H4] [K1 K2 K3 K4]. constructor.
  - by rewrite K1.
  - intros l n H. by apply K2,H2.
  - intros p H. by apply K3,H3.
  - intros l v H. by apply K4,H4.
Qed.

Lemma return_capacity σ τ n :
  return_change σ τ -> capacity σ n -> capacity τ n.
Proof.
  intros [_ _ H _] (a & Hdiv & Hmin & Hmax & Hp). exists a.
  split; first done. split; first done. split; first done.
  intros p Ha. by apply H,Hp.
Qed.

Lemma release_change rf σ τ : released rf σ τ -> return_change σ τ.
Proof.
  intros [Hfree Htable]. constructor; first done.
  - intros l n. by eapply retiring_bounds.
  - intros p Hp. destruct (τ.(st_heap).(hs_heap) !! p) as [c|] eqn:Hc; last done.
    destruct (surviving_cell _ _ _ _ _ _ Hfree Hc) as [Hσ _]. congruence.
  - by eapply fields_retired.
Qed.

Lemma helper_change σ h :
  extends_heap σ.(st_heap) h -> h.(hs_heap) = σ.(st_heap).(hs_heap) ->
  return_change σ (entry_state σ h).
Proof.
  intros Hmore Hsame. constructor; first done.
  - intros l n. by eapply growing_bounds.
  - cbn [entry_state st_heap]. by rewrite Hsame.
  - destruct Hmore as [Hb [Ha _]]. by apply fields_grow.
Qed.

Lemma store_free l old value σ :
  length old = length value ->
  stack_bytes l old 0 σ.(st_heap).(hs_heap) ->
  ∀ p, σ.(st_heap).(hs_heap) !! p = None -> (updated l old value σ).(st_heap).(hs_heap) !! p = None.
Proof.
  intros Hlen (i & _ & Hbytes).
  intros p Hp.
  have Hout : p < l.2 ∨ l.2 + length old ≤ p.
  { destruct (decide (l.2 ≤ p < l.2 + length old)) as [H|]; last lia.
    by rewrite (Hbytes p H) in Hp. }
  cbn [updated locked heap_fmap st_heap hs_heap]. unfold heap_upd.
  rewrite !heap_update_lookup_not_in_range; [done|lia|lia].
Qed.

Lemma store_capacity l old value σ n :
  length old = length value -> stack_bytes l old 0 σ.(st_heap).(hs_heap) ->
  capacity σ n -> capacity (updated l old value σ) n.
Proof.
  intros Hlen Hread (a & Hdiv & Hmin & Hmax & Hfree). exists a.
  split; first done. split; first done. split; first done. intros p Hp.
  by apply (store_free _ _ _ _ Hlen Hread), Hfree.
Qed.

Lemma store_change l old value σ :
  length old = length value -> stack_bytes l old 0 σ.(st_heap).(hs_heap) ->
  block_kind σ.(st_heap) l StackAlloc -> return_change σ (updated l old value σ).
Proof.
  intros Hlen Hread Hkind. constructor; try done.
  - by apply store_free.
  - by apply fields_stored.
Qed.

Lemma capacity_reserve σ n : capacity σ n -> reserve σ no_caller σ n.
Proof.
  intros (a & H). apply (start_reserve _ _ a); last done.
  intros i al Hi. by rewrite /no_caller /= lookup_empty in Hi.
Qed.

(* A finite leaf run may modify its data and use its own stack.
   Its allocation history bounds the bytes it could have retained. *)
Lemma capacity_after_leaf σ τ extra a n :
  heap_state_invariant τ.(st_heap) ->
  below τ.(st_heap).(hs_allocs) a ->
  free_area (with_caller σ extra) a n ->
  capacity (with_caller τ extra) n.
Proof.
  intros [Hinv _] Hb (Hdiv & Hmin & Hmax & Hfree). exists a.
  split; first done. split; first done. split; first done.
  intros p Hp. specialize (Hfree p Hp).
  cbn [with_caller with_heap st_heap hs_heap] in Hfree |- *.
  apply lookup_union_None in Hfree as [_ He]. apply lookup_union_None. split; last done.
  destruct (τ.(st_heap).(hs_heap) !! p) as [c|] eqn:Hc; last done.
  destruct (Hinv _ _ Hc) as (al & Hi & Hrange). specialize (Hb _ _ Hi).
  change (al_start al ≤ p < al_end al) in Hrange. lia.
Qed.
