From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership RootList Tracing GraphEdit TupleLoans.

Section Pins.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.

  (* Repeated occurrences contribute independently to the authoritative
     multiset. Releasing the temporary loans preserves any other roots
     acquired by the body, even for the same identities. *)
  Lemma pin h rs xs :
    Forall (live h) xs ->
    tracing_state γ h rs ==∗
    tracing_state γ h (rs ⊎ list_to_set_disj xs) ∗ list_roots γ xs.
  Proof.
    iIntros (Hlive) "[Hs Hfacts]".
    iMod (acquire_list_roots γ h rs xs Hlive with "Hs") as "[Hs Hr]". by iFrame.
  Qed.

  Lemma unpin h rs xs :
    tracing_state γ h rs -∗ list_roots γ xs ==∗
    tracing_state γ h (rs ∖ list_to_set_disj xs).
  Proof.
    iIntros "[Hs Hfacts] Hr".
    iMod (release_list_roots with "Hs Hr") as "Hs". by iFrame.
  Qed.

  Lemma balanced h rs xs :
    tracing_state γ h (rs ⊎ list_to_set_disj xs) -∗ list_roots γ xs ==∗
    tracing_state γ h rs.
  Proof.
    iIntros "Hs Hr". iMod (unpin with "Hs Hr") as "Hs".
    replace ((rs ⊎ list_to_set_disj xs) ∖ list_to_set_disj xs) with rs by multiset_solver.
    done.
  Qed.

  Context {W Handle : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable heap : W -> object_heap Id.
  Variable η : gname.
  Local Notation state := (edit_state γ heap η).
  Variable receive : Handle -> Id -> iProp Σ.
  Variable children : Id -> list Id.

  (* The projection is stable across the worlds of this profile.
     A client is responsible for establishing that nested objects stay
     reachable from a live receiver, e.g. through immutable tuple edges. *)
  Lemma supply_pins :
    (∀ w t, live (heap w) t -> Forall (live (heap w)) (children t)) ->
    (∀ h t, receive h t -∗ root γ t) ->
    ⊢ supply state receive (λ h t, (receive h t ∗ list_roots γ (children t))%I).
  Proof.
    intros Hlive Hreceiver. iIntros "!>" (h t w) "Hi Hw".
    iAssert (⌜live (heap w) t⌝)%I as %Ht.
    { iApply (edit_root with "Hw"). by iApply Hreceiver. }
    iDestruct "Hw" as (rs) "(Hs & Hv & He)".
    iMod (pin _ _ _ (Hlive _ _ Ht) with "Hs") as "[Hs Hr]".
    iModIntro. iFrame "Hi Hr". iSplitL "Hs Hv He". { iExists _. by iFrame. }
    iIntros (after err) "[Hi Hr] Hw". iDestruct "Hw" as (rs') "(Hs & Hv & He)".
    iMod (unpin with "Hs Hr") as "Hs".
    iModIntro. iFrame "Hi". iExists _. by iFrame.
  Qed.
End Pins.
