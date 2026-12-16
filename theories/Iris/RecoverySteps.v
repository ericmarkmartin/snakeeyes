From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheProgram PreserveError
  CountedRecovery FilterLedger RemovalProgram.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap CountedTransition CountedRecovery
  ModuleRemoval RegisteredReply RegisteredRemoval.

Section Start.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.

  Lemma start_raised (s : S) rs old :
    heap_closed pool -> rooted pool rs -> live pool old ->
    ⊢ |==> ∃ γ η, group_facts γ (records pool) ∗ prior_retirements γ pool ∗
      ([∗ mset] x ∈ rs, root γ x) ∗ CountedTransition.counted γ pool η s rs (Some old).
  Proof.
    iIntros (Hclosed Hrs Hold).
    have Hlive : rooted pool (rs ⊎ {[+ old +]}).
    { intros x. rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
      intros [Hx| ->]; [by apply Hrs|done]. }
    iMod (bootstrap_graph pool _ Hclosed Hlive)
      as (γ) "([Hs Hfacts] & Hprior & Hroots)".
    iEval (rewrite big_sepMS_disj_union big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[Hrs Hold]".
    iMod (ghost_var_alloc (s,Some old)) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hfacts Hprior Hrs". by iFrame.
  Qed.
End Start.

Section Steps.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable p : CacheProgram.program S Id.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation hold := (root γ).
  Local Notation merge := (chain_error c).
  Local Notation saved rs old := (rs ⊎ {[+ old +]}).

  (* Expose the intermediate saved root to clients that also reason
     about reentrant operations during the removal. *)
  Lemma save_step s rs old :
    store s rs (Some old) ==∗ hold old ∗ store s (saved rs old) None.
  Proof.
    iIntros "Hw".
    iPoseProof (implement_take γ pool η $! old (s,rs) with "Hw") as "H".
    iMod (realize_take γ pool η old _ with "H") as (_) "H".
    iDestruct "H" as (u ->) "H". by iFrame.
  Qed.

  Lemma delete_step key s rs out t :
    supported p c pool -> run_delete p c key s = (out,t) ->
    hold key -∗ store s rs None ==∗ hold key ∗ store t rs (pending out).
  Proof.
    iIntros (Hok Hrun) "Hkey Hw".
    iPoseProof (delete_ok p c pool γ η Hok $! key (s,rs) with "Hkey Hw") as "H".
    iMod (realize_delete p c pool γ η key _ with "H") as (r) "H".
    iDestruct "H" as ([u us] Hstep) "[[Hkey _] Hw]".
    apply (proj1 (balanced_status _ _) (track_delete p c key) s rs r u us)
      in Hstep as [Hplain ->].
    apply (RemovalProgram.delete_ok p c key s) in Hplain.
    rewrite Hrun in Hplain. destruct Hplain as [-> ->]. by iFrame.
  Qed.

  Lemma finish_step old err s rs e t :
    safe pool merge -> resume merge old err s = (e,t) ->
    hold old -∗ store s (saved rs old) err ==∗ store t rs (Some e).
  Proof.
    iIntros (Hok Hrun) "Hold Hw".
    iPoseProof (implement_finish γ pool η merge Hok
      $! old err (s,saved rs old) with "Hold Hw") as "H".
    iMod (realize_finish γ pool η merge (old,err) _ with "H") as (other) "H".
    iDestruct "H" as ([u us] [Hrestore Hroots]) "Hw".
    have Heq : other = e ∧ u = t.
    { destruct err as [new|].
      - unfold resume in Hrun. cbn [fst restore] in Hrestore.
        by rewrite /report /EffectProgram.reported Hrun in Hrestore.
      - cbn [fst restore] in Hrestore. by injection Hrun as <- <-. }
    have Hr : us = rs by cbn [snd] in Hroots; multiset_solver.
    destruct Heq as [-> ->]. subst us. by iFrame.
  Qed.
End Steps.
