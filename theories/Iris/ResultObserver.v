From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects LastRoot CacheProgram
  Weakrefs WeakStorage WeakHandoff ListenerProbe.
From SnakeEyes.Iris Require Import Ownership Reference CountedTransition RegisteredResult
  WeakStorage WeakHandoff.

(* Connect the caller's counted return ledger to an independent weak
   observation of the same graph. Registering the observer and testing
   its target must leave exactly one new ordinary root, for the observer.
   The callback is held by an edge, not a temporary root. *)
Section Observer.
  Context `{Countable Id} {S E : Type}.
  Variable hooks : weak_hooks Id E.
  Variable h : object_heap Id.
  Variable ref obj cb : Id.
  Local Notation model := (stored_weak hooks).
  Local Notation cls := (weak_class hooks WeakRef).
  Local Notation base := (WeakWorld h ∅).
  Definition watching := register_weak base ref cls WeakRef obj (Some cb).
  Definition expired := expire watching obj.
  Definition notified := remove_listener expired ref cls.
  Definition tested :=
    make_weak model WeakRef obj (Some cb) base (Returned ref) watching /\
    read_weak model AcquireTarget ref watching (Returned (Some obj)) watching.
  Definition delivered :=
    inspect_weak expired ref = Some (WeakEntry WeakRef None (Some cb)) /\
    inspect_weak notified ref = Some (WeakEntry WeakRef None None) /\
    read_weak model AcquireTarget ref notified (Returned None) notified /\
    read_weak model BorrowTarget ref notified (Returned None) notified.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id), !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Implicit Types (rs : gmultiset Id) (s : S).
  Local Notation more rs := (rs ⊎ {[+ ref +]}).

  Definition observed κ rs s : iProp Σ :=
    (⌜tested⌝ ∗ weak_origin κ ref WeakRef obj ∗ root γ ref ∗ object_fact γ ref 1 (weak_record cls (Some cb)) ∗
     ghost_map_auth κ 1 (links watching) ∗ returned γ (weak_heap watching) η (more rs) (Returned obj) s)%I.

  Local Notation completed := (clear_weakrefs (listener_cleanup hooks) obj expired notified).
  Definition finished κ rs s : iProp Σ :=
    (⌜tested ∧ delivered ∧ completed⌝ ∗ weak_origin κ ref WeakRef obj ∗ root γ ref ∗ retired γ obj ∗
     object_fact γ ref 1 (weak_record cls None) ∗ ghost_map_auth κ 1 (links notified) ∗
     counted γ (weak_heap notified) η s (more rs) None)%I.

  (* A successful weak lock temporarily adds a strong root. Return it
     immediately and preserve both the registry and the caller's ledger. *)
  Lemma probe_live κ rs :
    live (weak_heap watching) obj ->
    weak_store γ κ watching rs -∗ weak_origin κ ref WeakRef obj -∗
    root γ ref ==∗
    weak_store γ κ watching rs ∗ root γ ref ∗
    ⌜read_weak model AcquireTarget ref watching (Returned (Some obj)) watching⌝.
  Proof.
    iIntros (Hlive) "Hs Ho Hr".
    iMod (acquire_target hooks γ κ watching rs ref WeakRef obj with "Hs Ho Hr")
      as "(Hs & Hr & Hprobe & %Hread)".
    have Htarget : weak_target (weak_heap watching) obj = Some obj by apply weak_target_exact.
    rewrite Htarget in Hread. iEval (rewrite Htarget) in "Hs Hprobe".
    iMod (drop_weak_last with "Hs Hprobe") as "Hs". by iFrame.
  Qed.

  Lemma probe_result κ rs :
    weak_store γ κ watching rs -∗ weak_origin κ ref WeakRef obj -∗
    root γ ref -∗ root γ obj ==∗
    weak_store γ κ watching rs ∗ root γ ref ∗ root γ obj ∗
    ⌜read_weak model AcquireTarget ref watching (Returned (Some obj)) watching⌝.
  Proof.
    iIntros "Hs Ho Hr Hobj".
    iDestruct (weak_root_live with "Hs Hobj") as %Hlive. iFrame "Hobj".
    iApply (probe_live κ rs Hlive with "Hs Ho Hr").
  Qed.

  Lemma observe_result rs s :
    h !! ref = None -> is_class h cls -> live h cb -> supports_weak hooks base obj ->
    returned γ h η rs (Returned obj) s ==∗ ∃ κ, observed κ rs s.
  Proof.
    iIntros (Hfresh Hcls Hcb Hsupport) "[Hobj (Hs & Hv & _)]".
    iDestruct (root_live with "Hs Hobj") as %Hlive.
    iMod (new_weak_store with "Hs") as (κ) "Hs".
    have Hlive_cb : ∀ c, Some cb = Some c -> live h c by intros other [= <-].
    iMod (create_weak hooks γ κ base (rs ⊎ {[+ obj +]}) ref WeakRef obj (Some cb)
      Hfresh (lookup_empty _) Hcls Hlive Hlive_cb Hsupport with "Hs")
      as "(Hs & Hr & #Ho & Hd & %Hmake)".
    iMod (probe_result κ _ with "Hs Ho Hr Hobj") as "([Hs Hlinks] & Hr & Hobj & %Hread)".
    iModIntro. iExists κ. iFrame "Ho Hr Hd Hlinks". iSplit; first done.
    iFrame "Hobj Hv". simpl.
    replace (more rs ⊎ {[+ obj +]}) with (more (rs ⊎ {[+ obj +]})) by multiset_solver.
    iExact "Hs".
  Qed.

  (* Consume any temporary and probe again. Even if the temporary
     aliases the result, the caller's own occurrence keeps it alive. *)
  Lemma release_framed (p : program S Id) κ rs s y :
    root γ y -∗ observed κ (rs ⊎ {[+ y +]}) s ==∗
    observed κ rs (dispose p y None s) ∗
    ⌜read_weak model AcquireTarget ref watching (Returned (Some obj)) watching⌝.
  Proof.
    iIntros "Hy (%Htest & #Ho & Hr & Hd & Hlinks & Hobj & Hw)".
    have Hrs : more (rs ⊎ {[+ y +]}) ⊎ {[+ obj +]} =
      more rs ⊎ {[+ obj +]} ⊎ {[+ y +]} by multiset_solver.
    iEval (simpl; rewrite Hrs) in "Hw".
    iMod (release_root p γ (weak_heap watching) η (more rs ⊎ {[+ obj +]}) (Returned y) s
      with "[Hy Hw]") as "(Hs & Hv & _)"; first by iFrame.
    iMod (probe_result κ (more rs ⊎ {[+ obj +]}) with "[Hs Hlinks] Ho Hr Hobj")
      as "([Hs Hlinks] & Hr & Hobj & %Hread)"; first by iFrame.
    iModIntro. iSplit; last done. iFrame "Ho Hr Hd Hlinks Hobj Hs Hv". done.
  Qed.

  (* The listener runs with its own pair of roots. Its failed lock
     issues no root. The returned Python None is a successful reply
     and must be consumed before either job root is released. *)
  Lemma deliver_listener κ rs :
    is_callable hooks notified cb -> live (weak_heap notified) (none_id hooks) ->
    inspect_weak expired ref = Some (WeakEntry WeakRef None (Some cb)) ->
    inspect_weak notified ref = Some (WeakEntry WeakRef None None) ->
    weak_store γ κ notified (rs ⊎ {[+ ref +]} ⊎ {[+ cb +]}) -∗
    weak_origin κ ref WeakRef obj -∗ retired γ obj -∗ job_roots γ κ obj (ref,cb) ==∗
    weak_store γ κ notified rs ∗ ⌜delivered ∧ completed⌝.
  Proof.
    iIntros (Hcall Hnone Hbefore Hafter) "Hs #Ho #Hdead (_ & Hr & Hcb)".
    iDestruct (read_retired hooks γ κ notified _ ref WeakRef obj
      with "Hs Ho Hr Hdead") as %(Hdetached & _ & Hb & _).
    iAssert (⌜weak_target (weak_heap notified) obj = None⌝)%I as %Ht.
    { iDestruct "Hs" as "[Hs _]". iDestruct (retired_absent with "Hs Hdead") as %[Hgone _].
      iPureIntro. by rewrite /weak_target Hgone. }
    iMod (acquire_target hooks γ κ notified _ ref WeakRef obj with "Hs Ho Hr")
      as "(Hs & Hr & Hprobe & %Ha)".
    iEval (rewrite Ht) in "Hs Hprobe". rewrite Ht in Ha.
    iMod (promote_weak_live _ _ _ _ _ Hnone with "Hs") as "[Hs Hnone]".
    iMod (drop_weak_last with "Hs Hnone") as "Hs".
    iMod (drop_weak_last with "Hs Hcb") as "Hs".
    iMod (drop_weak_last with "Hs Hr") as "$".
    iModIntro. iPureIntro. split; first done.
    apply (clear_listener hooks obj ref cb expired eq_refl Hbefore Hdetached). done.
  Qed.

  (* The caller may still own the target elsewhere, or a strong edge
     may now keep it alive. Check both in the actual observed graph,
     including the observer's new edge to the listener. *)
  Lemma release_observed (p : program S Id) κ rs s d :
    is_callable hooks notified cb -> live (weak_heap notified) (none_id hooks) ->
    last_root (weak_heap watching) (more rs) obj = true ->
    object_fact γ obj 1 d -∗ observed κ rs s ==∗
    finished κ rs (dispose p obj None s).
  Proof.
    iIntros (Hcall Hnone Hlast) "Hobj (%Htest & #Ho & Hr & Hd & Hlinks & Hreturned)".
    iMod (release_root p γ (weak_heap watching) η (more rs) (Returned obj) s
      with "Hreturned") as "(Hs & Hv & _)".
    have Hedges := last_isolated _ _ _ Hlast.
    have Hfree := proj1 (proj1 (last_root_exact _ _ _) Hlast).
    iDestruct (object_lookup with "Hs Hobj") as %Hdata.
    iMod (probe_live κ (more rs) (ex_intro _ d Hdata) with "[Hs Hlinks] Ho Hr")
      as "(Hs & Hr & %Hfinalizer)"; first by iFrame.
    iMod (expire_target γ κ watching (more rs) obj d Hfree Hedges
      with "Hs Hobj") as "[Hs #Hdead]".
    iMod (claim_listener γ κ expired (more rs) ref WeakRef obj cls cb
      with "Hs Ho Hdead Hd") as "(Hs & Hd & Hjob & %Hbefore & %Hafter)".
    iMod (deliver_listener κ (more rs) Hcall Hnone Hbefore Hafter with "Hs Ho Hdead Hjob")
      as "([Hs Hlinks] & %Hdone)".
    iModIntro. iFrame "Ho Hr Hdead Hd Hlinks Hs Hv". by iPureIntro.
  Qed.

  (* Drop the observer's own remaining root. The registry preserves
     the historical link, but neither identity can be promoted again. *)
  Theorem release_observer κ rs s :
    last_root (weak_heap notified) rs ref = true ->
    finished κ rs s ==∗
    retired γ obj ∗ retired γ ref ∗ weak_origin κ ref WeakRef obj ∗
    ghost_map_auth κ 1 (links notified) ∗
    counted γ (weak_heap (expire notified ref)) η s rs None.
  Proof.
    iIntros (Hlast) "(_ & #Ho & Hr & #Hdead & Hd & Hlinks & Hs & Hv & _)".
    iMod (drop_weak_last γ κ notified rs ref with "[Hs Hlinks] Hr") as "Hs"; first by iFrame.
    have Hedges := last_isolated _ _ _ Hlast.
    have Hfree := proj1 (proj1 (last_root_exact _ _ _) Hlast).
    iMod (expire_target γ κ notified rs ref _ Hfree Hedges with "Hs Hd")
      as "([Hs Hlinks] & #Href)".
    iModIntro. by iFrame "Hdead Href Ho Hlinks Hs Hv".
  Qed.
End Observer.
