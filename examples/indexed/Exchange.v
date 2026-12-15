From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Indexed ListExchange SequenceStorage
  SequenceProducts GraphCollection GraphCollectionAPI GraphList GraphListEdit GraphListExchange.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Ternary Stack Reference Status Array.
From SnakeEyes.Examples.Indexed Require Import Code Proof.

Section Exchange.
  Context `{!refinedcG Σ, Countable Id}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable runtime : queue_state Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable live : queue_state Id -> Id -> Prop.
  Variable address : queue_state Id -> Id -> loc.
  Local Notation table := (storage cfg).

  (* In the deferred profile the generated C body has the very same
     result and final world as the counted Iris execution. *)
  Lemma wp_exchange_exact client get inc set drop p i q x h xs n y w :
    val_to_Z i ssize_t = Some n -> row w x h xs ->
    (forall old g g', on_item_release (operations cfg) old g g' -> g' = g) ->
    let r := reply cfg profile w x h xs n y in
    fntbl_entry client (impl_client_list_exchange get set drop inc) -∗
    array_read_spec table runtime receiver owned live address ListStrong get -∗
    incref_spec runtime receiver owned inc -∗ list_set_spec table runtime receiver owned set -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ live_argument receiver q (Some y) -∗
    runtime w None -∗
    WP call_three client p i q {{ v, live_argument receiver q (Some y) ∗ receiver p x ∗
      new_ref_result runtime owned r.1 r.2 v }}.
  Proof.
    iIntros (Hi Hrow Hdefer r) "Hfn Hget Hinc Hset Htest Hp Hq Hw".
    have Hxs := public_contents (operations cfg) _ _ _ _ _ Hrow.
    iPoseProof (wp_list_exchange_client table runtime receiver owned live address client
      get inc set drop p i q x xs n y w Hi Hxs with "Hfn Hget Hinc Hset Htest Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hrun) "H".
    have Hr := reply_unique cfg profile w x h xs n y out after Hrow Hdefer Hrun.
    by rewrite /r -Hr.
  Qed.
End Exchange.

From SnakeEyes.Runtime Require Import SnapshotRetirement GraphCollectionExample.
From SnakeEyes.Iris Require Import Ownership GraphReclaim GraphList GraphListClient
  GraphListExample GraphListExchange.

Section Execution.
  Local Open Scope nat_scope.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Local Notation source := ({[+ 4 +]} : gmultiset nat).
  Local Notation pair := (source ⊎ {[+ 8 +]}).
  Local Notation state := (managed config).
  Local Notation run γ η δ ζ := (counted_exchange config γ η δ ζ profile).

  (* Store the list into itself, then exchange that very same slot a
     second time. The second result is an independent root on the list.
     Reclaiming the cycle requires spending both list roots. The first
     displaced item is still rooted afterward. *)
  Lemma exchange_cycle :
    ⊢ |==> ∃ γ η δ ζ,
      state γ η δ ζ (reclaim self_again 8) (source ⊎ {[+ 5 +]}) None ∗
      root γ 4 ∗ root γ 5 ∗ retired γ 8.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hsrc & Hx & %Hfree)".
    iMod (run γ η δ ζ built pair 8 header sample 0 8 eq_refl with "Hw Hx")
      as "(Hw & Hx & Hfive & _)".
    iMod (run γ η δ ζ self (pair ⊎ {[+ 5 +]}) 8 header [8;5;4] 0 8 eq_refl with "Hw Hx")
      as "(Hw & Hx & Hsecond & _)".
    iMod (consume config γ η δ ζ self_again (pair ⊎ {[+ 5 +]}) None 8
      with "Hw Hsecond") as "Hw".
    have Heq : pair ⊎ {[+ 5 +]} = (source ⊎ {[+ 5 +]}) ⊎ {[+ 8 +]} by multiset_solver.
    iEval (rewrite Heq) in "Hw".
    iMod (consume config γ η δ ζ self_again _ None 8 with "Hw Hx") as "Hw".
    iMod (remove_row config γ η δ ζ self_again _ None 8 header ListPayload [8;5;4]
      eq_refl with "Hw") as "[Hw Hretired]".
    { apply still_private. apply still_private. by apply disposable_extra. }
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* Recover after a rejected read. The value remains available for a
     successful retry. The single ownership transfer on the retry can
     also use the very same value as the displaced item. *)
  Lemma exchange_retry :
    ⊢ |==> ∃ γ η δ ζ,
      state γ η δ ζ (edit built 8 header sample) (pair ⊎ {[+ 4 +]}) None ∗
      root γ 4 ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hsrc & Hx & _)".
    iMod (run γ η δ ζ built pair 8 header sample (-1)%Z 4 eq_refl with "Hw Hsrc")
      as "(Hw & Hsrc & _)".
    iMod (GraphList.clear config γ η δ ζ built pair 6 with "Hw") as "Hw".
    iMod (run γ η δ ζ built pair 8 header sample 2 4 eq_refl with "Hw Hsrc")
      as "(Hw & Hsrc & Hother & _)".
    iModIntro. iExists γ,η,δ,ζ. iFrame "Hsrc Hx". iSplitL "Hw"; done.
  Qed.
End Execution.
