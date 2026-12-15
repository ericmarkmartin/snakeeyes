From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Contract.
Local Open Scope Z_scope.

(* Each live allocation has an exclusive deallocation right, even when
   the requested extent is empty. The authoritative map belongs to an
   allocator implementation. The public contracts accept any suitable
   block interpretation so another runtime can supply its own. *)
Definition allocationsΣ (P : Type) `{Countable P} : gFunctors :=
  #[ghost_mapΣ P (allocation_domain * nat)].

Section Ownership.
  Context `{Countable P, !ghost_mapG Σ P (allocation_domain * nat)}.
  Implicit Types (p q : P) (d : allocation_domain) (n : nat)
    (m : gmap P (allocation_domain * nat)).

  Definition allocations γ m := ghost_map_auth γ 1 m.
  Definition ticket γ d p n : iProp Σ := (p ↪[γ] (d,n))%I.

  Lemma begin_allocations : ⊢ |==> ∃ γ, allocations γ ∅.
  Proof. apply ghost_map_alloc_empty. Qed.

  Lemma allocate_ticket γ m d p n :
    m !! p = None ->
    allocations γ m ==∗ allocations γ (<[p := (d,n)]> m) ∗ ticket γ d p n.
  Proof. apply ghost_map_insert. Qed.

  Lemma ticket_exact γ m d p n :
    allocations γ m -∗ ticket γ d p n -∗ ⌜m !! p = Some (d,n)⌝.
  Proof. apply ghost_map_lookup. Qed.

  Lemma ticket_separate γ d d' p q n n' :
    ticket γ d p n -∗ ticket γ d' q n' -∗ ⌜p ≠ q⌝.
  Proof. apply ghost_map_elem_ne. Qed.

  Lemma free_ticket γ m d p n :
    allocations γ m -∗ ticket γ d p n ==∗ allocations γ (delete p m).
  Proof. apply ghost_map_delete. Qed.

  Lemma resize_ticket γ m d p q old n :
    (delete p m) !! q = None ->
    allocations γ m -∗ ticket γ d p old ==∗
    allocations γ (<[q := (d,n)]> (delete p m)) ∗ ticket γ d q n.
  Proof.
    iIntros (Hq) "Hm Hp". iMod (free_ticket with "Hm Hp") as "Hm".
    by iApply (allocate_ticket with "Hm").
  Qed.

  Lemma resize_in_place γ m d p old n :
    allocations γ m -∗ ticket γ d p old ==∗
    allocations γ (<[p := (d,n)]> m) ∗ ticket γ d p n.
  Proof. apply ghost_map_update. Qed.
End Ownership.

Section Contracts.
  Context {Σ : gFunctors} {P B N : Type}.
  Variable null : P.
  Variable zero : B.
  Variable limit : Z.
  Variable amount : N -> Z -> Prop.
  Variable block : allocation_domain -> P -> list B -> iProp Σ.
  Variable d : allocation_domain.

  Definition input_block p old : iProp Σ :=
    match old with
    | None => ⌜p = null⌝
    | Some bytes => block d p bytes
    end.

  Definition alloc_post req p : iProp Σ :=
    (⌜p = null⌝ ∨ ∃ data, ⌜p ≠ null ∧ allocation zero limit req data⌝ ∗ block d p data)%I.

  Definition realloc_post p old n q : iProp Σ :=
    ((⌜q = null⌝ ∗ input_block p old) ∨
      ∃ data, ⌜q ≠ null ∧ resized limit old n data⌝ ∗ block d q data)%I.

  Definition malloc_spec (entry : binding Σ N P) :=
    (□ ∀ v n, ⌜amount v n⌝ -∗ run entry v (alloc_post (Uninitialized n)))%I.

  Definition calloc_spec (entry : binding Σ (N * N) P) :=
    (□ ∀ a b n k, ⌜amount a n⌝ -∗ ⌜amount b k⌝ -∗
       run entry (a,b) (alloc_post (Zeroed n k)))%I.

  Definition realloc_spec (entry : binding Σ (P * N) P) :=
    (□ ∀ p v old n, ⌜amount v n⌝ -∗ input_block p old -∗
       run entry (p,v) (realloc_post p old n))%I.

  Definition free_spec (entry : binding Σ P unit) :=
    (□ ∀ p old, input_block p old -∗ run entry p (λ _, emp))%I.

  Lemma run_calloc_overflow entry a b n k :
    amount a n -> amount b k -> limit < n * k ->
    calloc_spec entry -∗ run entry (a,b) (λ p, ⌜p = null⌝)%I.
  Proof.
    iIntros (Ha Hb Hlarge) "#Hapi".
    iPoseProof ("Hapi" $! a b n k with "[//] [//]") as "Hcall".
    iApply (run_wand with "Hcall"). iIntros (p) "[Hnull|Hpost]"; first done.
    iDestruct "Hpost" as (data [_ Halloc]) "_".
    exfalso. exact (oversized zero limit (Zeroed n k) data Hlarge Halloc).
  Qed.

  Lemma run_realloc_null entry v n :
    amount v n -> realloc_spec entry -∗ run entry (null,v) (alloc_post (Uninitialized n)).
  Proof.
    iIntros (Hv) "#Hapi". iPoseProof ("Hapi" $! null v None n with "[//] [//]") as "Hcall".
    iApply (run_wand with "Hcall").
    iIntros (p) "[[Hnull _]|Hpost]"; first by iLeft.
    iDestruct "Hpost" as (data [Hnz Hsize]) "Hblock".
    iRight. iExists data. iFrame. iPureIntro. split; first done.
    apply resize_null. exact Hsize.
  Qed.

  Lemma run_realloc_oversized entry p old v n :
    amount v n -> limit < n ->
    realloc_spec entry -∗ input_block p old -∗
    run entry (p,v) (λ q, ⌜q = null⌝ ∗ input_block p old)%I.
  Proof.
    iIntros (Hv Hbig) "#Hapi Hold".
    iApply (run_wand with "(Hapi [//] Hold)"). iIntros (q) "[H|Hpost]"; first done.
    iDestruct "Hpost" as (data [_ [Hsize _]]) "_". exfalso. lia.
  Qed.
End Contracts.
