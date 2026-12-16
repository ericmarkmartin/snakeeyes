From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.Iris Require Import Contract Memory.
From SnakeEyes.CAPI Require Import Indexed Binding Memory.
From SnakeEyes.CPython Require Import MemoryTable MemoryFrame MemoryOps.

Local Open Scope Z_scope.

(* A client storing the raw result of realloc may need a particular
   representation of NULL. The ordinary realloc interface specifies
   only val_to_loc. Preserve the same input and output block protocol
   while optionally recording the extra representation guarantee. *)
Definition realloc_decode (canonical : bool) (r : val) (q : loc) :=
  val_to_loc r = Some q ∧ (canonical = true -> q = NULL_loc -> r = val_of_loc NULL_loc).

Section Result.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable d : allocation_domain.

  Definition realloc_result canonical (api : loc) :=
    realloc_spec NULL_loc (max_int ssize_t) size_arg (owned_block token) d
      (caesium_binding (λ a : loc * val, call_index api a.1 a.2) (realloc_decode canonical)).

  Lemma realloc_result_general api :
    realloc_api token d api -∗ realloc_result false api.
  Proof.
    iIntros "#Hapi !>" (p v old n Hv) "Hold".
    iPoseProof ("Hapi" $! p v old n with "[] Hold") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "(%q & %Hr & Hpost)".
    iExists q. iFrame. by iPureIntro; split; [done|discriminate].
  Qed.

  Definition realloc_answer p old n (r : val) :=
    (∃ q, ⌜realloc_decode true r q⌝ ∗
      realloc_post NULL_loc (max_int ssize_t) (owned_block token) d p old n q)%I.

  Definition realloc_canonical_callback tbl :=
    (□ ∀ (p : loc) v old n, ⌜size_arg v n⌝ -∗ ⌜n ≤ max_int ssize_t⌝ -∗
      input_block NULL_loc (owned_block token) d p old -∗
      WP Call (Val (mem_realloc tbl)) [Val (mem_context tbl); Val p; Val v]
        {{ realloc_answer p old n }})%I.

  (* The oversized return is canonical in CPython itself. The callback
     obligation concerns only requests that pass the size guard. *)
  Theorem wp_realloc_canonical tbl N rt api :
    fntbl_entry api (memory_body rt d ReallocOp) -∗ fixed_allocator N rt d tbl -∗
    realloc_canonical_callback tbl -∗ realloc_result true api.
  Proof.
    iIntros "#Hapi #Htable #Hcallback !>" (p v old n Hv) "Hold".
    iMod (read_slots _ _ _ _ ReallocOp with "Htable") as "Hslots".
    iApply (wp_domain_realloc _ _ _ _ _ _ _ (realloc_answer p old n) Hv with "Hapi Hslots").
    rewrite /memory_request. destruct (decide (n > max_int i64)) as [Hlarge|Hsmall].
    - iExists NULL_loc. iSplit; first by iPureIntro; split; [apply val_to_of_loc|done].
      iLeft. by iFrame.
    - iApply ("Hcallback" with "[] [] Hold"); first done. iPureIntro.
      change (n ≤ max_int i64). lia.
  Qed.
End Result.
