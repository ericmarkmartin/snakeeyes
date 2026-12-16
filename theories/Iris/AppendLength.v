From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram
  Length ContainerSize Indexed SequenceStorage GraphTuple HintExample GraphCollection
  GraphCollectionAPI GraphIndex GraphList GraphListEdit GraphSlot GraphSigned SignedScript GraphSize
  AppendLength.
From SnakeEyes.Iris Require Import Contract Argument Effects Ownership Publication Methods OperatorPhase
  Realization RealizeEffects DependentEffect IndexDispatch GraphList GraphListEdit GraphListAPI
  GraphMeasure GraphListRelease GraphSigned SignedScript GraphSize SignedExecution.

(* A typed call on a list borrows one receiver endpoint. The self
   append implementation uses that handle for both argument positions. *)
Section Typed.
  Context `{Countable Id} {Σ : gFunctors} {Handle : Type}.
  Local Notation state := (queue_state Id).
  Variable active : state -> option Id -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.

  Definition list_call {A : Type} (action : Id -> effect state A Id)
      (entry : binding Σ Handle (api_result A Id)) : iProp Σ :=
    (□ ∀ p x w, ⌜SignedScript.available w x = true⌝ -∗
      receiver p x -∗ active w None -∗
      run_effect active entry p (action x) w (λ _ _, receiver p x))%I.

  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable m : Z.
  Variable reported : length_value m.
  Local Notation first := (λ x, related (AppendLength.append cfg profile x)).
  Lemma return_after {A} (value : A) append :
    list_call first append -∗
    list_call (respond cfg profile value)
      (chain_binding append (pure_binding (λ _, value))).
  Proof.
    iIntros "#H !>" (p x w Hrow) "Hp Hw".
    iApply (run_chain active append _ p (first x) (λ _, succeed value) w (λ _ _, receiver p x)
      with "(H [//] Hp Hw) []").
    - by iIntros (e after _) "Hp".
    - iIntros (a after _) "Hp Hw". by iApply (run_succeed with "Hw Hp").
  Qed.

  Lemma report_on_success append :
    list_call first append -∗
    list_call (method cfg profile m reported)
      (chain_binding append (pure_binding (λ _, reported))).
  Proof. apply return_after. Qed.
End Typed.

Section Services.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable m : Z.
  Variable reported : length_value m.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation hold := (root γ).
  Local Notation loan := (logical_handle hold).
  Local Notation first := (λ x, related (AppendLength.append cfg profile x)).
  Local Notation reserve := (missing profile).
  Local Notation sq := (AppendLength.callbacks cfg profile m reported).
  Local Notation mp := (AppendLength.mapping cfg m).
  Local Notation size := (AppendLength.size cfg profile m reported).
  Local Notation signed := (AppendLength.signed cfg profile m reported).
  Local Notation work := (GraphListAPI.append cfg γ η δ ζ profile).
  Local Notation count := (GraphMeasure.measure cfg γ η δ ζ m ListPayload).

  Definition self := reindex_binding work (λ x, (x,x)).
  Definition answer {A} (value : A) := chain_binding self (pure_binding (λ _, value)).
  Definition callback := answer reported.

  Lemma realize_self : realizable self.
  Proof.
    exact (realize_reindex work (λ x, (x,x))
      (GraphListAPI.realize_append cfg γ η δ ζ profile)).
  Qed.

  Lemma realize_answer {A} (value : A) : realizable (answer value).
  Proof. apply realize_chain; [exact realize_self|apply realize_pure]. Qed.

  Lemma realize_callback : realizable callback.
  Proof. apply realize_answer. Qed.

  Lemma self_contract : ⊢ list_call active loan first self.
  Proof.
    iIntros "!>" (p x w Hyes) "[-> Hx] Hw".
    rewrite /SignedScript.available in Hyes.
    destruct (target w x) as [[h xs]|] eqn:Ht; last discriminate.
    iDestruct "Hw" as (rs) "Hw".
    rewrite /self /GraphListAPI.append !reindexed_effect.
    iApply (run_worker cfg γ η δ ζ profile w rs x h xs (Insert None x) _
      (proj1 (target_exact _ _ _ _) Ht) with "Hw Hx").
    iIntros (_) "Hw Hx". iExists (GraphListEdit.execute cfg profile w x h xs (Insert None x)).2.
    iSplit; first by iPureIntro; rewrite /related /AppendLength.append Ht.
    iSplitL "Hx"; first by iFrame. by iExists rs.
  Qed.

  Lemma answer_contract {A} (value : A) :
    ⊢ list_call active loan (respond cfg profile value) (answer value).
  Proof.
    iApply (return_after active loan cfg profile value self with "[]"). iApply self_contract.
  Qed.

  Lemma sequence_contract : ⊢ sequence_spec cfg m γ η δ ζ sq callback.
  Proof.
    iPoseProof (answer_contract reported) as "#H".
    iIntros "!>" (x w Henabled) "Hx Hw".
    iPoseProof ("H" $! x x w with "[//] [Hx] Hw") as "Hcall"; first by iFrame.
    iApply (run_effect_wand active callback with "Hcall"). by iIntros (out after _) "[_ Hx]".
  Qed.

  Lemma mapping_contract :
    ⊢ mapping_spec cfg m γ η δ ζ SignedScript.available mp count.
  Proof.
    iIntros "!>" (x w Hyes) "Hx Hw".
    rewrite /SignedScript.available in Hyes.
    destruct (target w x) as [[h xs]|] eqn:Ht; last discriminate.
    have Hrow := proj1 (target_exact _ _ _ _) Ht.
    have Hxs := public_contents (operations cfg) _ _ _ _ _ Hrow.
    iDestruct "Hw" as (rs) "Hw".
    iPoseProof (run_measure cfg γ η δ ζ m ListPayload w rs x xs Hxs with "Hw") as "H".
    iApply (run_wand count with "H"). iIntros (out) "[-> Hw]".
    iExists w. iFrame "Hx". iSplit; last by iExists rs.
    iPureIntro. by exists xs.
  Qed.

  Lemma run_size protocol x w answer after :
    effect_at (size protocol x) w answer after ->
    hold x -∗ active w None ==∗ hold x ∗ active after (pending answer).
  Proof.
    iIntros (Hstep) "Hx Hw".
    iApply (GraphSize.execute cfg m γ η δ ζ sq SignedScript.available mp callback count
      protocol x w answer after realize_callback
      (realize_measure cfg γ η δ ζ m ListPayload) Hstep with "[] [] Hx Hw").
    - iApply sequence_contract.
    - iApply mapping_contract.
  Qed.

  (* Keep the inherited item implementations. Only the sequence
     measurement callback differs from the reversing class. *)
  Variable drop : binding Σ Id unit.
  Local Notation inherited := (SignedScript.services cfg reserve m γ η δ ζ drop).

  Definition services : GraphSigned.callbacks Σ Id m := {|
    call_length := callback;
    call_read := call_read inherited;
    call_write := call_write inherited;
    missing_read := missing_read inherited;
    missing_write := missing_write inherited
  |}.

  Lemma reads : ⊢ GraphSigned.read_spec cfg m sq γ η δ ζ services.
  Proof.
    iSplit; first iApply sequence_contract.
    iDestruct (SignedScript.reads cfg reserve m γ η δ ζ drop) as "[_ H]". done.
  Qed.

  Lemma reads_terminate : GraphSigned.reads_terminate m services.
  Proof.
    split; first exact realize_callback.
    exact (proj2 (SignedScript.reads_terminate cfg reserve m γ η δ ζ drop)).
  Qed.

  Lemma run_get w x i answer next :
    effect_at (λ start, sequence_read signed x start i) w answer next ->
    hold x -∗ active w None ==∗ hold x ∗ success_refs hold answer ∗ active next (pending answer).
  Proof.
    iIntros (Hstep) "Hx Hw".
    iApply (SignedExecution.get cfg reserve m sq γ η δ ζ services w x i answer next
      reads_terminate Hstep with "[] Hx Hw"). iApply reads.
  Qed.

  Variable R : gmultiset Id -> Id -> state -> state -> Prop.

  Lemma writes :
    drops cfg γ η δ ζ R drop -∗ GraphSigned.write_spec cfg m sq γ η δ ζ services.
  Proof.
    iIntros "Hdrop". iSplit; first iApply sequence_contract.
    iDestruct (SignedScript.writes cfg reserve m γ η δ ζ drop R with "Hdrop") as "[_ H]". done.
  Qed.

  Lemma writes_terminate : realizable drop -> GraphSigned.writes_terminate m services.
  Proof.
    intros Hdrop. split; first exact realize_callback.
    exact (proj2 (SignedScript.writes_terminate cfg reserve m γ η δ ζ drop Hdrop)).
  Qed.

  Lemma run_change w x i v answer next :
    realizable drop -> effect_at (λ start, sequence_write signed v x start i) w answer next ->
    drops cfg γ η δ ζ R drop -∗ hold x -∗ accepted_ref hold v -∗ active w None ==∗
    hold x ∗ accepted_ref hold v ∗ active next (pending answer).
  Proof.
    iIntros (Hdrop Hstep) "#Hdrop Hx Hv Hw".
    iApply (SignedExecution.change cfg reserve m sq γ η δ ζ services drop R w x i v answer next
      (writes_terminate Hdrop) Hdrop Hstep with "[] Hdrop Hx Hv Hw").
    by iApply (writes with "Hdrop").
  Qed.
End Services.
