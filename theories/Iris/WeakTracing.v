From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing Weakrefs WeakStorage.
From SnakeEyes.Iris Require Import Ownership Collection Tracing WeakStorage.

Section WeakTracing.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id)}.
  Implicit Types (γ : object_names) (κ : gname) (w : weak_world Id)
    (roots : gmultiset Id) (ref obj cls cb : Id) (k : weak_kind).

  Definition weak_sweep w roots := WeakWorld (sweep (weak_heap w) roots) (links w).

  Definition weak_trace γ κ w roots : iProp Σ :=
    (weak_store γ κ w roots ∗ group_facts γ (records (weak_heap w)))%I.

  Lemma marked_listener γ κ w roots ref cls cb :
    object_at (weak_heap w) ref (weak_record cls (Some cb)) ->
    ref ∈ mark (weak_heap w) roots ->
    weak_store γ κ w roots -∗ ⌜cb ∈ mark (weak_heap w) roots⌝.
  Proof.
    iIntros (Href Hmarked) "[Hs _]". iDestruct (trace_valid with "Hs") as %[Hheap Hroots].
    iPureIntro. apply (mark_exact _ _ Hheap Hroots). eapply ReachEdge.
    - exact (proj1 (mark_exact _ _ Hheap Hroots _) Hmarked).
    - exact Href.
    - apply weak_edges. by right.
  Qed.

  Lemma weak_trace_sweep γ κ w roots :
    weak_trace γ κ w roots ==∗
    weak_trace γ κ (weak_sweep w roots) roots ∗
      retired_facts γ (candidates (weak_heap w) roots).
  Proof.
    iIntros "[[Hs Hlinks] Hfacts]".
    iMod (trace_sweep γ (weak_heap w) roots with "[$Hs $Hfacts]") as "([Hs Hfacts] & Hdead & _)".
    iModIntro. by iFrame.
  Qed.

  (* Splice the new listener-free record back into the graph. The two
     pending-job roots take over from the former strong callback edge. *)
  Lemma claim_traced_listener γ κ w roots ref k obj cls cb :
    object_at (weak_heap w) ref (weak_record cls (Some cb)) ->
    let after := remove_listener w ref cls in
    weak_origin κ ref k obj -∗ retired γ obj -∗ weak_trace γ κ w roots ==∗
    weak_trace γ κ after (roots ⊎ {[+ ref +]} ⊎ {[+ cb +]}) ∗
      job_roots γ κ obj (ref, cb) ∗ ⌜inspect_weak after ref = Some (WeakEntry k None None)⌝.
  Proof.
    iIntros (Href after) "#Horigin #Hdead [Hs Hfacts]".
    have Hlookup : records (weak_heap w) !! ref = Some (weak_record cls (Some cb)).
    { by apply lookup_omap_id_Some. }
    iDestruct (big_sepM_insert_acc _ _ _ _ Hlookup with "Hfacts") as "[Hfact Hreplace]".
    iMod (claim_listener γ κ w roots ref k obj cls cb with "Hs Horigin Hdead Hfact")
      as "(Hs & Hfact & Hjob & %Hview)".
    iModIntro. iFrame "Hs Hjob". iSplit; last by destruct Hview.
    rewrite /group_facts /after /remove_listener /= /records omap_insert /=.
    iApply ("Hreplace" with "Hfact").
  Qed.

  Lemma trace_and_claim γ κ w roots ref k obj cls cb d :
    object_at (weak_heap w) ref (weak_record cls (Some cb)) ->
    ref ∈ mark (weak_heap w) roots -> candidates (weak_heap w) roots !! obj = Some d ->
    let after := remove_listener (weak_sweep w roots) ref cls in
    weak_origin κ ref k obj -∗ weak_trace γ κ w roots ==∗
    weak_trace γ κ after (roots ⊎ {[+ ref +]} ⊎ {[+ cb +]}) ∗
      retired_facts γ (candidates (weak_heap w) roots) ∗
      job_roots γ κ obj (ref, cb) ∗ ⌜inspect_weak after ref = Some (WeakEntry k None None)⌝.
  Proof.
    iIntros (Href Hmarked Hobj after) "#Horigin Hs".
    iMod (weak_trace_sweep with "Hs") as "[Hs #Hretired]".
    iDestruct (retired_member _ _ _ _ Hobj with "Hretired") as "#Hgone".
    iMod (claim_traced_listener γ κ (weak_sweep w roots) roots ref k obj cls cb
      with "Horigin Hgone Hs") as "(Hs & Hjob & %Hview)".
    { by apply sweep_record. }
    iModIntro. iFrame "Hretired". by iFrame.
  Qed.

  (* A later trace between scheduling and delivery cannot collect
     the callback or the weak reference. The old target stays dead. *)
  Lemma notification_survives_trace γ κ w roots obj ref cb :
    weak_trace γ κ w roots -∗ retired γ obj -∗ job_roots γ κ obj (ref, cb) ==∗
    weak_trace γ κ (weak_sweep w roots) roots ∗ job_roots γ κ obj (ref, cb) ∗
      ⌜let h := weak_heap (weak_sweep w roots) in
        live h ref /\ live h cb /\ ~live h obj⌝.
  Proof.
    iIntros "Hs #Hdead (Horigin & Hr & Hcb)".
    iMod (weak_trace_sweep with "Hs") as "([[Hs Hlinks] Hfacts] & _)".
    iDestruct (root_live with "Hs Hr") as %Href.
    iDestruct (root_live with "Hs Hcb") as %Hcb.
    iDestruct (retired_absent with "Hs Hdead") as %[_ Hgone].
    iModIntro. by iFrame.
  Qed.
End WeakTracing.

(* Both weak objects survive. Only the listener is a strong child.
   Promoting the target before tracing adds a root and saves it. *)
Example traced_aliases :
  let roots := {[+ 3 +]} ⊎ {[+ 4 +]} in
  let after := weak_sweep Aliases.paired roots in
  candidates (weak_heap Aliases.paired) roots !! 1 = Some Aliases.data /\
  candidates (weak_heap Aliases.paired) roots !! 2 = None /\
  inspect_weak after 3 = Some (WeakEntry WeakRef None (Some 2)) /\
  inspect_weak after 4 = Some (WeakEntry Proxy None None) /\
  candidates (weak_heap Aliases.paired) Aliases.promoted !! 1 = None.
Proof. vm_compute. by repeat split. Qed.
