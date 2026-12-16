From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ImportLevel DirectImport
  CacheProgram CacheLedger ImportSurface ImportLedger ImportRunner ByteImportRunner.
From SnakeEyes.Iris Require Import Contract Methods Ownership Loan SuccessLoan
  RegisteredStorage RegisteredReply RegisteredCache RegisteredResult CountedTransition
  Realization DirectAssembly ImportLedger.

(* Run the real assembled import operations up to the point where
   the absolute name and the candidate are both held. The caller can
   take the result copy, test reachability and observe each drop. *)
Section Acquire.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : ImportSurface.callbacks S Id.
  Variable h : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation p := (cache_ops c).
  Local Notation inst := (ImportSurface.counted c).
  Local Notation current := (registered γ h η).
  Local Notation call := (answer γ h η).
  Local Notation ops := (services p h γ η).
  Local Notation access := (opened p γ h η).
  Local Notation announce := (call (λ _,None) (notify c)).
  Local Notation loader := (call Some (fetch c)).
  Local Notation stored := (CountedTransition.counted γ h η).
  Local Notation stage := (DirectAssembly.acquire inst access ops announce loader).

  Lemma candidate_ok :
    supported c h ->
    ⊢ success_loan current hold (λ key x,hold key ∗ hold x)%I (obtain inst) stage.
  Proof.
    intros (Hcache & Ha & Hl).
    iDestruct (assemble_acquire inst access hold ops announce loader current with
      "[] [] []") as "[$ _]".
    - iApply (supplied p h γ η Hcache).
    - iApply (implement_reply γ h η _ _ hold Ha).
    - iApply (implement_reply γ h η _ _ hold Hl).
  Qed.

  Lemma realize_candidate : realizable stage.
  Proof.
    apply realize_assembly; [apply realize_services|apply realize_answer|apply realize_answer].
  Qed.

  Lemma acquire_candidate key s rs x t :
    supported c h -> run_obtain c key s = (Returned x,t) ->
    hold key -∗ stored s (rs ⊎ {[+ key +]}) None ==∗
    hold key ∗ returned γ h η (rs ⊎ {[+ key +]}) (Returned x) t.
  Proof.
    iIntros (Hok Hrun) "Hkey Hw".
    iPoseProof (candidate_ok Hok $! key (s,rs ⊎ {[+ key +]}) with "Hkey Hw") as "H".
    iMod (realize_candidate key _ with "H") as (out) "H".
    iDestruct "H" as ([after more] Hstep) "[Hres Hw]".
    apply (track_acquire c key s rs out after more) in Hstep as [Hactual ->].
    apply (obtain_ok c key s) in Hactual. rewrite Hrun in Hactual.
    destruct Hactual as [-> ->]. iDestruct "Hres" as "[$ $]".
    iModIntro. iEval (simpl; rewrite /issued_roots /= left_id assoc) in "Hw". simpl. iExact "Hw".
  Qed.

  (* The decoder and each implicit reference increment are implemented
     by the same counted reply binding. Neither consumes an input. *)
  Lemma read_result {A : Type} (read : A -> S -> api_result Id Id * S) a s rs x t :
    read a s = (Returned x,t) -> live h x ->
    stored s rs None ==∗ returned γ h η rs (Returned x) t.
  Proof.
    iIntros (Hreply Hlive) "Hw".
    iPoseProof (run_answer γ h η Some read (λ _,None) a (s,rs) with "Hw") as "H".
    { by rewrite /= Hreply. }
    iMod (realize_answer γ h η Some read a _ with "H") as (out) "H".
    iDestruct "H" as (next Hnext) "H".
    rewrite /observe /reply /= Hreply in Hnext. injection Hnext as -> ->.
    by iFrame.
  Qed.

  Lemma take_copy s rs x :
    hold x -∗ stored s rs None ==∗ hold x ∗ returned γ h η rs (Returned x) s.
  Proof.
    iIntros "Hx Hw". iDestruct "Hw" as "(Hs & Hv & _)".
    iDestruct (root_live with "Hs Hx") as %Hlive. iFrame "Hx".
    iApply (read_result (λ x s,(Returned x,s)) x _ _ _ _ eq_refl Hlive).
    by iFrame.
  Qed.

  (* The caller's name occurrence remains in [rs]. Both temporary
     roots and the copied result are returned separately. *)
  Lemma candidate_pair key s rs x t :
    supported c h -> run_obtain c key s = (Returned x,t) ->
    hold key -∗ stored s rs None ==∗
    hold key ∗ hold key ∗ hold x ∗
    returned γ h η (rs ⊎ {[+ key +]} ⊎ {[+ x +]}) (Returned x) t.
  Proof.
    iIntros (Hok Hget) "Hkey Hw".
    iMod (take_copy s rs key with "Hkey Hw") as "($ & Habs & Hw)".
    iMod (acquire_candidate key s rs x t Hok Hget with "Habs Hw") as "($ & Hx & Hw)".
    iApply (take_copy with "Hx Hw").
  Qed.
End Acquire.

Section Decoded.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable b : source S Id.
  Local Notation c := (callbacks b).
  Variable h : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation stored := (CountedTransition.counted γ h η).
  Local Notation name key := ({[+ key +]}).

  Theorem prepare_bytes input s rs key decoded x t :
    supported c h -> ready h Some (decode_name b) ->
    decode_name b input s = (Returned key,decoded) ->
    run_obtain c key decoded = (Returned x,t) ->
    stored s rs None ==∗
    hold key ∗ hold key ∗ hold x ∗
    returned γ h η (rs ⊎ name key ⊎ name key ⊎ name x) (Returned x) t.
  Proof.
    iIntros (Hok Hsafe Hdecode Hget) "Hw".
    specialize (Hsafe input s). rewrite Hdecode in Hsafe.
    iMod (read_result h γ η (decode_name b) input s rs key decoded Hdecode Hsafe with "Hw")
      as "[Hkey Hw]".
    iApply (candidate_pair c h γ η key decoded (rs ⊎ name key) x t Hok Hget with "Hkey Hw").
  Qed.
End Decoded.
