From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeStart NativeLocals NativeSpace NativeCapacity
  NativeInitialize NativeExtension NativeReserve.

(* Contiguous pointer-sized slots on the target ABI. The caller may
   initialize any subset of its locals before the pending call. *)
Definition slot_within (lo hi : addr) (l : loc) :=
  has_layout_loc l void* ∧ lo ≤ l.2 ∧ l.2 + 8 ≤ hi.

Definition empty_interval h (lo hi : addr) :=
  ∀ p, lo ≤ p < hi -> h.(hs_heap) !! p = None.

Definition writes_within (lo hi : addr) (h t : heap_state) :=
  t.(hs_allocs) = h.(hs_allocs) ∧
  ∀ p, p < lo ∨ hi ≤ p -> t.(hs_heap) !! p = h.(hs_heap) !! p.

Lemma write_local_within lo hi h t l old v :
  writes_within lo hi h t ->
  slot_within lo hi l -> length old = 8%nat -> length v = 8%nat ->
  writes_within lo hi h (local_update t l old v).
Proof.
  intros [Hid Hbytes] (_ & Hlo & Hhi) Hold Hv. split; first done.
  intros p Hp. cbn [local_update hs_heap]. unfold heap_upd.
  rewrite !heap_update_lookup_not_in_range; [by apply Hbytes|lia|lia].
Qed.

(* Discard the base's cells when reconstructing the additional
   memory. Any change in the chosen interval belongs to the caller. *)
Lemma caller_writes h extra future lo hi t :
  separate_from extra future -> below future.(hs_allocs) lo ->
  empty_interval h lo hi -> writes_within lo hi (with_heap h extra) t ->
  ∃ added, t = with_heap h added ∧ separate_from added future.
Proof.
  intros Hsep Hbelow Hempty [Hid Hbytes].
  exists {| hs_allocs := extra.(hs_allocs); hs_heap := t.(hs_heap) ∖ h.(hs_heap) |}.
  cbn [with_heap hs_heap hs_allocs] in Hid,Hbytes. split.
  - have Heq : t.(hs_heap) = h.(hs_heap) ∪ (t.(hs_heap) ∖ h.(hs_heap)).
    { apply map_eq. intros p.
      destruct (h.(hs_heap) !! p) as [c|] eqn:E.
      2: by rewrite lookup_union_r // lookup_difference E.
      have Hout : p < lo ∨ hi ≤ p.
      { destruct (decide (lo ≤ p < hi)) as [Hp|Hp]; last lia.
        by rewrite (Hempty p Hp) in E. }
      by rewrite Hbytes // !lookup_union_l'; eexists. }
    unfold with_heap. cbn [hs_heap hs_allocs]. rewrite -Heq -Hid. by destruct t.
  - intros i al Hal. destruct (Hsep _ _ Hal) as [Hi Hfree]. split; first done.
    intros p Hp. specialize (Hbelow _ _ Hal). unfold al_end in Hbelow.
    cbn [hs_heap]. apply lookup_difference_None.
    destruct (h.(hs_heap) !! p) as [c|] eqn:E; first by right; eexists.
    left. rewrite Hbytes; last lia. by rewrite lookup_union_r // Hfree.
Qed.

Lemma grow_words base extra future lo hi vs :
  separate_from extra future -> below future.(hs_allocs) lo ->
  (8 | lo) -> min_alloc_start ≤ lo -> lo + 8 * length vs ≤ hi -> hi ≤ max_alloc_end ->
  empty_interval (with_heap base extra) lo hi ->
  Forall (λ v : val, length v = 8%nat) vs ->
  ∃ ls h added,
    alloc_new_blocks (with_heap base extra) StackAlloc ls vs h ∧
    Forall (slot_within lo (lo + 8 * length vs)) ls ∧
    h = with_heap base added ∧ separate_from added future ∧
    empty_interval h (lo + 8 * length vs) hi.
Proof.
  revert extra lo. induction vs as [|v vs IH]; intros extra lo Hsep Hbelow
    [d Hd] Hmin Hbound Hmax Hfree Hsize.
  - exists [],(with_heap base extra),extra. split; first constructor.
    split; first constructor. split; first done. split; first done.
    replace (lo + 8 * length ([] : list val)) with lo by (simpl; lia). done.
  - apply Forall_cons in Hsize as [Hv Htail]. cbn [length] in Hbound.
    pose (σ := with_heap base extra).
    destruct (fresh_ids (σ.(hs_allocs) ∪ future.(hs_allocs))) as (i & j & Hi & _).
    apply lookup_union_None in Hi as [Hi Hfresh].
    pose (m := {| hs_heap := heap_alloc lo v i σ.(hs_heap);
                  hs_allocs := <[i:=Allocation lo (length v) true StackAlloc]> σ.(hs_allocs) |}).
    have Ha : alloc_new_block σ StackAlloc (slot i lo) v m.
    { refine (AllocNewBlock σ (slot i lo) i StackAlloc v _ _ _ _); [done|done| |].
      - change (min_alloc_start ≤ lo ∧ lo + length v ≤ max_alloc_end). lia.
      - intros p Hp. apply Hfree. cbn [slot snd] in Hp. lia. }
    destruct (grow_caller _ _ _ _ _ _ _ Hsep Hbelow Hfresh Ha) as (more & Hm & Hmore).
    have Hlimit : below future.(hs_allocs) (lo+8).
    { intros k al Hk. specialize (Hbelow _ _ Hk). lia. }
    have Hnext : empty_interval (with_heap base more) (lo+8) hi.
    { rewrite -Hm. intros p Hp. cbn [m hs_heap]. unfold heap_alloc.
      rewrite heap_update_lookup_not_in_range; [apply Hfree; lia|lia]. }
    destruct (IH more (lo+8) Hmore Hlimit ltac:(exists (d+1); lia)
      ltac:(lia) ltac:(lia) Hmax Hnext Htail)
      as (ls & h & added & Halloc & Hls & Heq & Hadded & Hlast).
    rewrite -Hm in Halloc. exists (slot i lo :: ls),h,added.
    split; first by econstructor.
    cbn [length]. replace (lo + 8 * S (length vs)) with (lo + 8 + 8 * length vs) by lia.
    split; last done. constructor.
    + split.
      * unfold has_layout_loc, aligned_to. case_match; first by exists d. done.
      * cbn [slot snd]. split; lia.
    + eapply Forall_impl; first exact Hls. intros l (Hl & Ha' & Hb).
      split; first done. split; lia.
Qed.

Lemma reserve_words base future σ (k n : nat) vs :
  length vs = (2*k)%nat -> Forall (λ v : val, length v = 8%nat) vs ->
  reserve base future σ (k+n) ->
  ∃ lo hi ls h, alloc_new_blocks σ.(st_heap) StackAlloc ls vs h ∧
    Forall (slot_within lo hi) ls ∧
    (∀ t, writes_within lo hi h t -> reserve base future (entry_state σ t) n).
Proof.
  intros Hlen Hsize (extra & lo & -> & Hsep & Hb & Hdiv & Hmin & Hmax & Hfree).
  pose (hi := lo + 8 * length vs).
  destruct (grow_words base.(st_heap) extra future lo (lo + 16 * (k+n)%nat) vs
    Hsep Hb Hdiv Hmin ltac:(lia) Hmax Hfree Hsize)
    as (ls & h & added & Halloc & Hls & Heq & Hsep' & Hfree').
  exists lo,hi,ls,h. split; first done. split; first done.
  have Hempty : empty_interval base.(st_heap) lo hi.
  { intros p Hp. unfold hi in Hp. specialize (Hfree p ltac:(lia)).
    cbn [with_caller with_heap st_heap hs_heap] in Hfree.
    by apply lookup_union_None in Hfree as [H _]. }
  intros t Hwrite. have Hw := Hwrite. rewrite Heq in Hw.
  destruct (caller_writes _ _ _ _ _ _ Hsep' Hb Hempty Hw) as (more & Ht & Hmore).
  exists more,hi. split; first by rewrite Ht. split; first done.
  unfold hi. split.
  - intros i al Hlookup. specialize (Hb _ _ Hlookup). lia.
  - split; [destruct Hdiv as [d Hd]; exists (d + length vs); lia|].
    split; first lia. split; first lia.
    intros p Hp. cbn [entry_state st_heap]. rewrite (proj2 Hwrite); [apply Hfree'; lia|].
    unfold hi. lia.
Qed.

(* Split the list at the boundary between locals and arguments. *)
Lemma allocated_parts h kind ls xs ys out :
  alloc_new_blocks h kind ls (xs ++ ys) out ->
  ∃ as_ bs mid, ls = as_ ++ bs ∧
    alloc_new_blocks h kind as_ xs mid ∧ alloc_new_blocks mid kind bs ys out.
Proof.
  revert h ls. induction xs as [|v xs IH]; intros h ls Ha.
  - exists [],ls,h. split; first done. split; [constructor|done].
  - inversion Ha as [|? k ? l ? ? ? ? Hv Hr]; subst.
    destruct (IH _ _ Hr) as (as_ & bs & mid & -> & Hfirst & Hlast).
    eexists (_ :: as_),bs,mid. split; first reflexivity.
    split; last done. by econstructor.
Qed.

Lemma allocated_length h kind ls vs out :
  alloc_new_blocks h kind ls vs out -> length ls = length vs.
Proof. intros Ha. induction Ha; simpl; congruence. Qed.

Lemma word_layouts lo hi ls layouts :
  length ls = length layouts -> Forall (slot_within lo hi) ls ->
  Forall (λ ly, ly = void*) layouts -> Forall2 has_layout_loc ls layouts.
Proof.
  revert layouts. induction ls as [|l ls IH]; intros [|ly lys] Hlen Hls Hlys;
    try discriminate; first constructor.
  apply Forall_cons in Hls as [[Hl _] Hls].
  apply Forall_cons in Hlys as [-> Hlys].
  constructor; first done. by apply IH; first injection Hlen.
Qed.

Lemma reserve_word_frame base future σ (k n : nat) fn vs :
  length (local_values fn ++ vs) = (2*k)%nat ->
  length vs = length (f_args fn) ->
  Forall (λ v : val, length v = 8%nat) (local_values fn ++ vs) ->
  Forall (λ ly, ly = void*) (f_args fn).*2 ->
  Forall (λ ly, ly = void*) (f_local_vars fn).*2 ->
  reserve base future σ (k+n) ->
  ∃ lo hi args locals h, frame_storage fn vs σ args locals h ∧
    Forall (slot_within lo hi) locals ∧
    (∀ t, writes_within lo hi h t -> reserve base future (entry_state σ t) n).
Proof.
  intros Hk Hlen Hword Hargs Hlocals Hreserve.
  destruct (reserve_words _ _ _ _ _ _ Hk Hword Hreserve)
    as (lo & hi & ls & h & Halloc & Hslots & Hnext).
  destruct (allocated_parts _ _ _ _ _ _ Halloc) as (locals & args & mid & -> & Hls & Has).
  apply Forall_app in Hslots as [Hl Ha].
  exists lo,hi,args,locals,h. split; last done.
  split; [eapply word_layouts; [|exact Ha|done]|].
  { by rewrite (allocated_length _ _ _ _ _ Has) length_fmap. }
  split; last by exists mid.
  eapply word_layouts; [|exact Hl|done].
  by rewrite (allocated_length _ _ _ _ _ Hls) /local_values !length_fmap.
Qed.
