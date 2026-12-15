From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import IdentityCode Identity.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Constants.
From SnakeEyes.Examples.Constants Require Import Code.
From SnakeEyes.CPython Require Import Increment ReferenceCounts CountWord ReleaseCounts.

Local Open Scope Z_scope.

Section HeaderIdentity.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Implicit Types (x y : Id) (h : object_heap Id).

  (* The low word may be shared at saturation. The upper word is
     exclusive, so distinct live objects cannot share a base address. *)
  Lemma upper_occupied p :
    upper_half p -∗ occupied (p +ₗ 4).
  Proof.
    iIntros "[_ Hhigh]". iDestruct "Hhigh" as (hi Hhi) "Hcell".
    have Hlen := val_to_Z_length _ _ _ Hhi.
    destruct hi as [|b tail]; first discriminate.
    change (b :: tail) with ([b] ++ tail)%list.
    rewrite heap_mapsto_app. iExists b. by iDestruct "Hcell" as "[$ _]".
  Qed.

  Lemma separate_headers h x y :
    live h x -> live h y -> upper_words ptr h -∗ ⌜(ptr x).2 = (ptr y).2 -> x = y⌝.
  Proof.
    intros [d Hx] [e Hy]. destruct (decide (x = y)) as [->|Hne]; first by iIntros "_".
    rewrite /upper_words (big_sepM_delete _ h x (Some d) Hx).
    iIntros "[Hx Hy]".
    iDestruct (big_sepM_lookup _ _ y (Some e) with "Hy") as "Hy".
    { by rewrite lookup_delete_ne. }
    iDestruct (upper_occupied with "Hx") as "Hx".
    iDestruct (upper_occupied with "Hy") as "Hy".
    iDestruct (occupied_separate with "Hx Hy") as %Hsep.
    change ((ptr x).2 + 4 <> (ptr y).2 + 4) in Hsep. iPureIntro. congruence.
  Qed.

  Lemma counted_alive h roots x :
    live h x -> physical_counts ptr outside h roots -∗
    loc_in_bounds (ptr x) 0 ∗ alloc_alive_loc (ptr x).
  Proof.
    iIntros (Hx) "Hcounts".
    iDestruct (expose_count ptr outside h roots x Hx with "Hcounts") as
      (n _) "[(#Hbounds & _ & Hcell) _]".
    iSplit; first by iApply (loc_in_bounds_shorten with "Hbounds"); lia.
    iDestruct "Hcell" as (v q [Hv _]) "Hcell".
    have Hlow : low_word (ptr x) = ptr x by rewrite /low_word offset_loc_0 /GetMemberLoc /= shift_loc_0.
    rewrite Hlow. iApply (heap_mapsto_alive with "Hcell").
    by rewrite (val_to_Z_length _ _ _ Hv).
  Qed.
End HeaderIdentity.

Section CountedIdentity.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.

  Local Notation runtime := (release_runtime γ ptr outside rest).
  Local Notation address := (λ _ : object_heap Id, ptr).

  Lemma wp_identity_on_counts client api :
    fntbl_entry api impl_Py_Is -∗ fntbl_entry client (impl_client_is api) -∗
    identity_spec runtime live address client.
  Proof.
    iIntros "Hapi Hclient".
    iApply (wp_linked_identity with "[] [] Hapi Hclient").
    - iIntros "!>" (h err x y Hx Hy) "Hw".
      iDestruct "Hw" as (roots) "(_ & _ & Hupper & _)".
      by iApply (separate_headers with "Hupper").
    - iIntros "!>" (h err x Hx) "Hw".
      iDestruct "Hw" as (roots) "(_ & Hcounts & _)".
      by iApply (counted_alive with "Hcounts").
  Qed.
End CountedIdentity.
