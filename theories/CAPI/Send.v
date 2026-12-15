From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol IteratorObjects Send.
From SnakeEyes.Iris Require Import Contract Send.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Reference ObjectCall Output.

Definition send_status {O E} (out : send_result O E) : Z :=
  match out with
  | Returned (Yielded, _) => 1
  | Returned (Completed, _) => 0
  | Raised _ => -1
  end.

Definition sent_item {O E} (out : send_result O E) :=
  match out with Returned (_, x) => Some x | Raised _ => None end.

Section Iterators.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable constructors : iterator_model W O E.

  Definition seq_iter_spec (api : loc) :=
    generic_seq_iter runtime receiver constructors (object_binding owned_ref (call_ptr api)).

  Definition call_iter_spec (api : loc) :=
    generic_call_iter runtime receiver constructors
      (object_binding owned_ref (λ ps : loc * loc, call_pair api ps.1 ps.2)).

  Variable m : send_model W O E.

  Definition send_binding (api : loc) : binding Σ (loc * loc) (send_result O E) :=
    reference_output owned_ref send_status sent_item
      (λ ps : loc * loc, call_three api ps.1 (val_of_loc ps.2)).

  Definition send_spec api :=
    generic_send_spec runtime receiver m (send_binding api).

  Definition send_post p q slot it x w v : iProp Σ :=
    (receiver p it ∗ receiver q x ∗ ∃ out after (ptr : loc),
      ⌜send_call m it x w out after⌝ ∗ ⌜val_to_Z v i32 = Some (send_status out)⌝ ∗
      slot ↦ val_of_loc ptr ∗ optional_ref owned_ref (sent_item out) (val_of_loc ptr) ∗
      runtime after (pending_error out))%I.

  Theorem send_spec_equiv api :
    send_spec api ⊣⊢
    (□ ∀ p q slot it x w, receiver p it -∗ receiver q x -∗ runtime w None -∗
      slot ↦|void*| -∗ WP call_three api p (val_of_loc q) slot {{ send_post p q slot it x w }})%I.
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p q slot it x w) "Hp Hq Hw Hslot".
      iPoseProof ("Hapi" $! (p,q) (it,x) w with "[$Hp $Hq] Hw") as "Hcall".
      iApply (wp_wand with "(Hcall Hslot)"). iIntros (v) "Hpost".
      iDestruct "Hpost" as (out ptr) "(Hz & Hslot & Hptr & Hpost)".
      iDestruct "Hpost" as (after) "(Hsend & [$ $] & Hw)".
      iExists out, after, ptr. by iFrame.
    - iIntros "#Hapi !>" ([p q] [it x] w) "[Hp Hq] Hw". iIntros (slot) "Hslot".
      iApply (wp_wand with "(Hapi Hp Hq Hw Hslot)"). iIntros (v) "(Hp & Hq & Hpost)".
      iDestruct "Hpost" as (out after ptr) "(Hsend & Hz & Hslot & Hptr & Hw)".
      iExists out, ptr. iFrame "Hz Hslot Hptr". iExists after. by iFrame.
  Qed.
End Iterators.
