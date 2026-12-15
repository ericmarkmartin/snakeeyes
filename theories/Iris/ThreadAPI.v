From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch ThreadAPI.
From SnakeEyes.Iris Require Import Contract.

(* The attached state and any required running guard belong to runtime.
   A detached state has a separate resource that survives changes to the
   shared world. A saved address alone cannot authorize an attachment. *)
Section API.
  Context {Σ : gFunctors} {W I V : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable runtime : W -> iProp Σ.
  Variable saved : T -> I -> iProp Σ.
  Variable thread_value : option T -> V -> Prop.
  Implicit Types (t : T) (i : I) (w : W) (v : V) (old next : option (T * I)).

  Definition init_threads_spec (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ w, runtime w -∗ run entry tt (λ _, runtime w))%I.

  Definition current_spec (observe : T -> I -> V -> Prop) (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ t i w, ⌜attached_thread model worker t i w⌝ -∗ runtime w -∗
      run entry tt (λ v, ⌜observe t i v⌝ ∗ runtime w))%I.

  (* A caller can query another known live state of the same interpreter
     on this worker while its own state is attached. *)
  Definition known_state_spec {A : Type} (select : T -> I -> A)
      (observe : T -> I -> V -> Prop) (entry : binding Σ A V) : iProp Σ :=
    (□ ∀ current t i w, ⌜attached_thread model worker current i w⌝ -∗
      ⌜usable_thread model worker t i w⌝ -∗ runtime w -∗
      run entry (select t i) (λ v, ⌜observe t i v⌝ ∗ runtime w))%I.

  Definition detached_post t i w : iProp Σ :=
    (∃ after, ⌜save_step model worker t i w after⌝ ∗ saved t i ∗ runtime after)%I.

  Definition save_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ t i w, ⌜attached_thread model worker t i w⌝ -∗ runtime w -∗
      run entry tt (λ v, ⌜thread_value (Some t) v⌝ ∗ detached_post t i w))%I.

  Definition release_thread_spec (entry : binding Σ T unit) : iProp Σ :=
    (□ ∀ t i w, ⌜attached_thread model worker t i w⌝ -∗ runtime w -∗
      run entry t (λ _, detached_post t i w))%I.

  Definition attach_spec (entry : binding Σ T unit) : iProp Σ :=
    (□ ∀ t i w, ⌜saved_state model worker t i w⌝ -∗ saved t i -∗ runtime w -∗
      run entry t (λ _, ∃ after, ⌜attach_step model worker t i w after⌝ ∗ runtime after))%I.

  (* On a self-swap, the running state supplies both ends of the
     transfer. A distinct replacement must already be saved. *)
  Definition separate_state old next : iProp Σ :=
    match next with
    | None => True%I
    | Some (t,i) => if decide (fst <$> old = Some t) then True%I else saved t i
    end.

  Definition swap_spec (entry : binding Σ (option T) V) : iProp Σ :=
    (□ ∀ old next w, ⌜can_swap model worker old next w⌝ -∗
      separate_state old next -∗ runtime w -∗
      run entry (fst <$> next) (λ v, ⌜thread_value (fst <$> old) v⌝ ∗ separate_state next old ∗
        ∃ after, ⌜swap_step model worker old next w after⌝ ∗ runtime after))%I.

  Definition round_post t i w : iProp Σ :=
    (∃ after, ⌜round_trip model worker t i w after⌝ ∗ runtime after)%I.

  Lemma restore_saved restore t i w :
    attach_spec restore -∗ detached_post t i w -∗ run restore t (λ _, round_post t i w).
  Proof.
    iIntros "#Hrestore H". iDestruct "H" as (released Hsave) "[Ht Hw]".
    have Hsaved := proj2 (proj2 (proj2 Hsave)).
    iApply (run_wand with "(Hrestore [//] Ht Hw)"). iIntros (u) "H".
    iDestruct "H" as (after Hattach) "Hw". iExists after. iFrame. iPureIntro. by exists released.
  Qed.

  Lemma current_after_restore query t i w :
    current_spec (λ t _, thread_value (Some t)) query -∗ round_post t i w -∗
    run query tt (λ v, ⌜thread_value (Some t) v⌝ ∗ round_post t i w)%I.
  Proof.
    iIntros "#Hquery H". iDestruct "H" as (after Hround) "Hw".
    have Hcurrent := proj1 (round_trip_current _ _ _ _ _ _ Hround).
    iApply (run_wand with "(Hquery [//] Hw)"). iIntros (v) "[$ Hw]". iExists after. by iFrame.
  Qed.

  Lemma allow_threads save restore query t i w :
    attached_thread model worker t i w ->
    save_spec save -∗ attach_spec restore -∗
    current_spec (λ t _, thread_value (Some t)) query -∗ runtime w -∗
    run save tt (λ p, ⌜thread_value (Some t) p⌝ ∗ run restore t (λ _,
      run query tt (λ v, ⌜thread_value (Some t) v⌝ ∗ round_post t i w)))%I.
  Proof.
    iIntros (Hcurrent) "#Hsave #Hrestore #Hquery Hw".
    iApply (run_wand with "(Hsave [//] Hw)"). iIntros (p) "[$ H]".
    iPoseProof (restore_saved with "Hrestore H") as "H". iApply (run_wand with "H").
    iIntros (u) "H". iApply (current_after_restore with "Hquery H").
  Qed.

  Lemma release_acquire release acquire t i w :
    attached_thread model worker t i w ->
    release_thread_spec release -∗ attach_spec acquire -∗ runtime w -∗
    run release t (λ _, run acquire t (λ _, round_post t i w)).
  Proof.
    iIntros (Hcurrent) "#Hrelease #Hacquire Hw".
    iApply (run_wand with "(Hrelease [//] Hw)"). iIntros (u) "H".
    iApply (restore_saved with "Hacquire H").
  Qed.

  Lemma swap_current entry t i w :
    attached_thread model worker t i w -> swap_spec entry -∗ runtime w -∗
    run entry (Some t) (λ v, ⌜thread_value (Some t) v⌝ ∗ round_post t i w)%I.
  Proof.
    iIntros (Hcurrent) "#Hswap Hw".
    iPoseProof ("Hswap" $! (Some (t,i)) (Some (t,i)) w with "[] [] Hw") as "H".
    - iPureIntro. split; first done. by destruct Hcurrent.
    - rewrite /separate_state /= decide_True; done.
    - iApply (run_wand with "H"). iIntros (v) "($ & _ & H)".
      iDestruct "H" as (after Hswap) "Hw". iExists after. iFrame.
      iPureIntro. exact (proj1 (self_swap model worker t i w after) Hswap).
  Qed.

  Lemma swap_out entry t i w :
    attached_thread model worker t i w -> swap_spec entry -∗ runtime w -∗
    run entry None (λ v, ⌜thread_value (Some t) v⌝ ∗ detached_post t i w)%I.
  Proof.
    iIntros (Hcurrent) "#Hswap Hw".
    iPoseProof ("Hswap" $! (Some (t,i)) None w with "[//] [//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "($ & Ht & H)".
    iDestruct "H" as (after Hswap) "Hw". iExists after. iFrame "Hw".
    iSplit; first by destruct Hswap. done.
  Qed.

  Lemma swap_in entry t i w :
    swap_spec entry -∗ detached_post t i w -∗
    run entry (Some t) (λ v, ⌜thread_value None v⌝ ∗ round_post t i w)%I.
  Proof.
    iIntros "#Hswap H". iDestruct "H" as (released Hsave) "[Ht Hw]".
    destruct (proj2 (proj2 (proj2 Hsave))) as [Husable Hdetached].
    iPoseProof ("Hswap" $! None (Some (t,i)) released with "[] [Ht] Hw") as "H".
    - iPureIntro. split; last done. split; last done. exact (proj1 Husable).
    - done.
    - iApply (run_wand with "H"). iIntros (v) "($ & _ & H)".
      iDestruct "H" as (after Hswap) "Hw". iExists after. iFrame.
      iPureIntro. exists released. split; first done. exact (proj2 Hswap).
  Qed.

  Lemma read_current query lookup (observe : T -> I -> V -> Prop) t i w :
    attached_thread model worker t i w ->
    current_spec (λ t _, thread_value (Some t)) query -∗
    known_state_spec (λ t _, t) observe lookup -∗ runtime w -∗
    run query tt (λ p, ⌜thread_value (Some t) p⌝ ∗
      run lookup t (λ v, ⌜observe t i v⌝ ∗ runtime w))%I.
  Proof.
    iIntros (Hcurrent) "#Hget #Hlookup Hw". have Husable := proj1 Hcurrent.
    iApply (run_wand with "(Hget [//] Hw)"). iIntros (p) "[$ Hw]".
    iApply ("Hlookup" $! t t i w with "[//] [//] Hw").
  Qed.
End API.
