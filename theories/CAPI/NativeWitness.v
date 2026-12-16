From caesium Require Import notation.

Local Open Scope Z_scope.

(* A successful check carries its derivation. Rejection says nothing
   about the program. In particular, we may reject unsupported syntax or
   a poor choice of stack slots. *)
Inductive checked {A : Type} (P : A -> Prop) : Type :=
| Accepted (x : A) : P x -> checked P
| Rejected : checked P.
Arguments Accepted {A P} x _.
Arguments Rejected {A P}.

Definition test (P : Prop) := checked (λ _ : unit, P).

(* Some of Caesium's decision procedures are opaque. Use transparent
   decisions here, keeping the propositions of the original rules. *)
Local Remove Hints prov_eq_dec byte_eq_dec mbyte_dec_eq alloc_kind_eq_dec
  allocation_eq_dec : typeclass_instances.
Local Instance prov_dec : EqDecision prov.
Proof. solve_decision. Defined.
Local Instance byte_dec : EqDecision byte.
Proof.
  intros x y. destruct (decide (byte_val x = byte_val y)) as [H|H].
  - left. by apply byte_eq.
  - right. by intros ->.
Defined.
Local Instance fragment_dec : EqDecision mbyte.
Proof. solve_decision. Defined.
Local Instance kind_dec : EqDecision alloc_kind.
Proof. solve_decision. Defined.
Local Instance meta_dec : EqDecision allocation.
Proof. solve_decision. Defined.
Local Instance lock_dec : EqDecision lock_state.
Proof. solve_decision. Defined.

Definition pointer (v : val) : checked (λ l, v = val_of_loc l).
Proof.
  destruct v as [|[b p|l n|] vs]; [exact Rejected|exact Rejected| |exact Rejected].
  destruct (decide ((MPtrFrag l n :: vs) = val_of_loc l)) as [H|]; last exact Rejected.
  exact (Accepted l H).
Defined.

Definition bounds (l : loc) (hs : heap_state) : test (heap_state_loc_in_bounds l 0 hs).
Proof.
  destruct l as [[|[i|]|] a]; [exact Rejected| |exact Rejected|exact Rejected].
  destruct (hs.(hs_allocs) !! i) as [al|] eqn:Ha; last exact Rejected.
  destruct (decide (min_alloc_start ≤ al.(al_start) ∧ al_end al ≤ max_alloc_end ∧
    al.(al_start) ≤ a ∧ a ≤ al_end al)) as [H|]; last exact Rejected.
  refine (Accepted tt _). exists i, al. rewrite /allocation_in_range /= Z.add_0_r. tauto.
Defined.

Definition aligned (l : loc) (ly : layout) : test (has_layout_loc l ly).
Proof.
  destruct (decide (l.2 = (l.2 / ly_align ly) * ly_align ly)) as [H|]; last exact Rejected.
  refine (Accepted tt _). unfold has_layout_loc, aligned_to.
  destruct caesium_config.enforce_alignment; last done.
  by exists (l.2 / ly_align ly).
Defined.

Fixpoint read_bytes (h : heap) (a : addr) (p : prov) (k : lock_state) (n : nat) :
    checked (λ v, length v = n ∧
      heap_lookup a v (λ i, p = ProvAlloc (Some i)) (λ lk, lk = k) h).
Proof.
  destruct n as [|n].
  - refine (Accepted [] _). done.
  - destruct (h !! a) as [[i lk b]|] eqn:Hb; last exact Rejected.
    destruct (decide (p = ProvAlloc (Some i) ∧ lk = k)) as [H|]; last exact Rejected.
    destruct (read_bytes h (Z.succ a) p k n) as [v Hv|]; last exact Rejected.
    refine (Accepted (b :: v) _). destruct Hv as [Hlen Hv].
    split; first by cbn [length]; rewrite Hlen. split; last done. by exists i,lk.
Defined.

Definition read_cell (h : heap) (l : loc) (ly : layout) (k : lock_state) :
    checked (λ v, heap_at l ly v (λ lk, lk = k) h).
Proof.
  destruct l as [[|[i|]|] a]; [exact Rejected| |exact Rejected|exact Rejected].
  destruct (aligned (ProvAlloc (Some i),a) ly) as [_ Ha|]; last exact Rejected.
  destruct (read_bytes h a (ProvAlloc (Some i)) k (ly_size ly)) as [v Hv|]; last exact Rejected.
  refine (Accepted v _). split; first by exists i. by split.
Defined.

Fixpoint vacant (h : heap) (a : addr) (n : nat) : test (heap_range_free h a n).
Proof.
  destruct n as [|n].
  - refine (Accepted tt _). intros x H. lia.
  - destruct (h !! a) as [b|] eqn:Ha; first exact Rejected.
    destruct (vacant h (Z.succ a) n) as [_ Hrest|]; last exact Rejected.
    refine (Accepted tt _). intros x H. destruct (decide (x = a)) as [->|].
    + done.
    + apply Hrest. lia.
Defined.

Definition put_stack (hs : heap_state) (l : loc) (v : val) :
    checked (alloc_new_block hs StackAlloc l v).
Proof.
  destruct l as [[|[i|]|] a]; [exact Rejected| |exact Rejected|exact Rejected].
  destruct (hs.(hs_allocs) !! i) as [al|] eqn:Ha; first exact Rejected.
  destruct (decide (min_alloc_start ≤ a ∧ a + length v ≤ max_alloc_end)) as [H|];
    last exact Rejected.
  destruct (vacant hs.(hs_heap) a (length v)) as [_ Hfree|]; last exact Rejected.
  refine (Accepted _ (AllocNewBlock hs (ProvAlloc (Some i),a) i StackAlloc v eq_refl Ha H Hfree)).
Defined.

Fixpoint stack_slots (hs : heap_state) (ls : list loc) (vs : list val) :
    checked (alloc_new_blocks hs StackAlloc ls vs).
Proof.
  destruct ls as [|l ls], vs as [|v vs]; [|exact Rejected|exact Rejected|].
  - exact (Accepted _ (AllocNewBlock_nil hs StackAlloc)).
  - destruct (put_stack hs l v) as [st Hs|]; last exact Rejected.
    destruct (stack_slots st ls vs) as [st' Hs'|]; last exact Rejected.
    refine (Accepted st' _). by eapply AllocNewBlock_cons.
Defined.

Definition pop_stack (hs : heap_state) (l : loc) (ly : layout) :
    checked (free_block hs StackAlloc l ly).
Proof.
  destruct l as [[|[i|]|] a]; [exact Rejected| |exact Rejected|exact Rejected].
  destruct (decide (hs.(hs_allocs) !! i = Some (Allocation a (ly_size ly) true StackAlloc)))
    as [Ha|]; last exact Rejected.
  destruct (read_bytes hs.(hs_heap) a (ProvAlloc (Some i)) (RSt 0) (ly_size ly))
    as [v Hv|]; last exact Rejected.
  refine (Accepted _ (FreeBlock hs (ProvAlloc (Some i),a) i ly StackAlloc v eq_refl Ha
    (proj1 Hv) (proj2 Hv))).
Defined.

Fixpoint pop_slots (hs : heap_state) (ls : list (loc * layout)) :
    checked (free_blocks hs StackAlloc ls).
Proof.
  destruct ls as [|[l ly] ls].
  - exact (Accepted _ (FreeBlocks_nil hs StackAlloc)).
  - destruct (pop_stack hs l ly) as [st Hs|]; last exact Rejected.
    destruct (pop_slots st ls) as [st' Hs'|]; last exact Rejected.
    refine (Accepted st' _). by eapply FreeBlocks_cons.
Defined.

Fixpoint slots_aligned (ls : list loc) (lys : list layout) :
    test (Forall2 has_layout_loc ls lys).
Proof.
  destruct ls as [|l ls], lys as [|ly lys]; [|exact Rejected|exact Rejected|].
  - refine (Accepted tt _). constructor.
  - destruct (aligned l ly) as [_ Hl|]; last exact Rejected.
    destruct (slots_aligned ls lys) as [_ Hls|]; last exact Rejected.
    refine (Accepted tt _). by constructor.
Defined.

Fixpoint values_fit (vs : list val) (lys : list layout) :
    test (Forall2 has_layout_val vs lys).
Proof.
  destruct vs as [|v vs], lys as [|ly lys]; [|exact Rejected|exact Rejected|].
  - refine (Accepted tt _). constructor.
  - destruct (decide (length v = ly_size ly)) as [Hv|]; last exact Rejected.
    destruct (values_fit vs lys) as [_ Hvs|]; last exact Rejected.
    refine (Accepted tt _). by constructor.
Defined.
