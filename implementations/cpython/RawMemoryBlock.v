From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryApi.

Local Open Scope Z_scope.

(* CPython requests one byte even when the public extent is zero. *)
Definition raw_extent (n : Z) := if decide (n = 0) then 1 else n.
Definition raw_factor (n k : Z) := if decide (n * k = 0) then 1 else n.
Definition raw_request req :=
  match req with
  | Uninitialized n => Uninitialized (raw_extent n)
  | Zeroed n k => Zeroed (raw_factor n k) (raw_factor k n)
  end.
Definition visible_bytes (n : Z) (data : val) := if decide (n = 0) then [] else data.

Lemma raw_product n k :
  raw_factor n k * raw_factor k n = raw_extent (n * k).
Proof. rewrite /raw_factor /raw_extent (Z.mul_comm k n). by destruct (decide (n * k = 0)). Qed.

Lemma raw_length req :
  requested (raw_request req) = raw_extent (requested req).
Proof. destruct req; first done. apply raw_product. Qed.

Lemma raw_positive n :
  0 ≤ n ≤ max_int ssize_t -> 0 < raw_extent n ≤ max_int ssize_t.
Proof. rewrite /raw_extent. destruct (decide (n = 0)); [done|lia]. Qed.

Lemma visible_length n data :
  Z.of_nat (length data) = raw_extent n -> Z.of_nat (length (visible_bytes n data)) = n.
Proof. rewrite /raw_extent /visible_bytes. destruct (decide (n = 0)); [by intros _; subst|done]. Qed.

Lemma visible_allocation req data :
  admissible (max_int ssize_t) req ->
  allocation zero_byte (max_int ssize_t) (raw_request req) data ->
  allocation zero_byte (max_int ssize_t) req (visible_bytes (requested req) data).
Proof.
  intros Hreq [_ [Hlen Hinit]]. rewrite raw_length in Hlen.
  split; first done. split; first by apply visible_length.
  rewrite /visible_bytes. destruct req; first done.
  destruct (decide (requested (Zeroed _ _) = 0)); done.
Qed.

Definition raw_input (old physical : option val) :=
  match old with
  | Some [] => ∃ b, physical = Some [b]
  | _ => physical = old
  end.

Lemma visible_resize old physical n data :
  raw_input old physical -> 0 ≤ n ≤ max_int ssize_t ->
  resized (max_int ssize_t) physical (raw_extent n) data ->
  resized (max_int ssize_t) old n (visible_bytes n data).
Proof.
  intros Hback Hn [_ [Hlen Hprefix]]. split; first done.
  split; first by apply visible_length.
  destruct old as [[|x xs]|]; [done| |done].
  change (physical = Some (x :: xs)) in Hback. subst physical.
  rewrite /visible_bytes. by destruct (decide (n = 0)).
Qed.

Section Block.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* For a zero-length request the public byte range is empty. Its
     ticket stores the backing byte for a later realloc or free. *)
  Definition raw_ticket d (p : loc) (n : nat) : iProp Σ :=
    match n with
    | O => (∃ b, token d p 1%nat ∗ p ↦ [b])%I
    | S _ => token d p n
    end.

  Variable d : allocation_domain.
  Local Notation block := (owned_block token).
  Local Notation visible := (owned_block raw_ticket).

  Lemma hide_byte p n data :
    Z.of_nat (length data) = raw_extent n ->
    block d p data -∗ visible d p (visible_bytes n data).
  Proof.
    rewrite /visible_bytes /raw_extent. destruct (decide (n = 0)) as [->|Hnz].
    - intros Hlen. destruct data as [|b [|x rest]]; [done| |exfalso; rewrite !length_cons in Hlen; lia].
      iIntros "[Ht Hb]". iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hb") as "#Hp".
      iSplitL "Ht Hb".
      + iExists b. by iFrame.
      + by rewrite heap_mapsto_nil.
    - intros Hlen. destruct data as [|x xs].
      + exfalso. apply Hnz. by rewrite -Hlen.
      + rewrite /owned_block /raw_ticket /=. by iIntros "$".
  Qed.

  Lemma recover_input p old :
    input_block NULL_loc visible d p old ⊣⊢
      ∃ physical, ⌜raw_input old physical⌝ ∗ input_block NULL_loc block d p physical.
  Proof.
    destruct old as [[|x xs]|].
    - iSplit.
      + iIntros "[Hticket _]". iDestruct "Hticket" as (b) "Hphysical".
        iExists (Some [b]). iSplit; last done. by iPureIntro; exists b.
      + iIntros "H". iDestruct "H" as (physical [b ->]) "Hphysical".
        by iApply (hide_byte p 0 [b] with "Hphysical").
    - rewrite /owned_block /raw_ticket /=. iSplit.
      + iIntros "H". iExists (Some (x :: xs)). simpl. by iFrame.
      + iIntros "H". iDestruct "H" as (physical ->) "H". simpl. done.
    - iSplit.
      + iIntros "H". iExists None. simpl. by iFrame.
      + iIntros "H". iDestruct "H" as (physical ->) "H". done.
  Qed.

  Lemma deliver_extent req r :
    admissible (max_int ssize_t) req ->
    delivered token d (raw_request req) r -∗ delivered raw_ticket d req r.
  Proof.
    iIntros (Hsize) "H". iDestruct "H" as (p Hp) "H".
    iExists p. iSplit; first done. iDestruct "H" as "[H|H]"; first by iLeft.
    iDestruct "H" as (data [Hnz Halloc]) "Hblock".
    iRight. iExists (visible_bytes (requested req) data). iSplit.
    - iPureIntro. split; first done. by apply visible_allocation.
    - iApply (hide_byte with "Hblock"). rewrite -raw_length. exact (proj1 (proj2 Halloc)).
  Qed.

  Lemma resize_extent old physical p n r :
    raw_input old physical -> 0 ≤ n ≤ max_int ssize_t ->
    resize_result token d p physical (raw_extent n) r -∗ resize_result raw_ticket d p old n r.
  Proof.
    iIntros (Hback Hn) "H". iDestruct "H" as (q Hq) "H".
    iExists q. iSplit; first done. iDestruct "H" as "[[-> Hold]|H]".
    - iLeft. iSplit; first done. rewrite recover_input. by iExists physical; iFrame.
    - iDestruct "H" as (data [Hnz Hres]) "Hblock".
      iRight. iExists (visible_bytes n data). iSplit.
      + iPureIntro. split; first done. exact (visible_resize _ _ _ _ Hback Hn Hres).
      + iApply (hide_byte with "Hblock"). exact (proj1 (proj2 Hres)).
  Qed.
End Block.

Section Ticket.
  Context `{!refinedcG Σ, !ghost_mapG Σ loc (allocation_domain * nat)}.

  (* With the generic allocator ghost map the backing allocation has
     extent one for either a zero- or a one-byte public request. *)
  Lemma raw_physical_ticket γ d p n :
    raw_ticket (ticket γ) d p n -∗ ticket γ d p (Nat.max n 1).
  Proof.
    destruct n as [|n]; last by rewrite Nat.max_l; [iIntros "$"|lia].
    iIntros "H". by iDestruct "H" as (b) "[$ _]".
  Qed.

  Lemma raw_ticket_exact γ m d p n :
    allocations γ m -∗ raw_ticket (ticket γ) d p n -∗ ⌜m !! p = Some (d, Nat.max n 1)⌝.
  Proof.
    iIntros "Hm Hticket". iApply (ticket_exact with "Hm").
    by iApply (raw_physical_ticket with "Hticket").
  Qed.

  Lemma raw_ticket_separate γ d d' p q n n' :
    raw_ticket (ticket γ) d p n -∗ raw_ticket (ticket γ) d' q n' -∗ ⌜p ≠ q⌝.
  Proof.
    iIntros "Ha Hb".
    iPoseProof (raw_physical_ticket with "Ha") as "Ha".
    iPoseProof (raw_physical_ticket with "Hb") as "Hb".
    by iApply (ticket_separate with "Ha Hb").
  Qed.
End Ticket.
