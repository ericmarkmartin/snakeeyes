From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed SequenceStorage
  DictWalk DictStorage GraphExtension ContainerAllocation ContainerPlan.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage DictStorage Realization.
From SnakeEyes.Iris Require Import Effects Loan ObjectCall Publication RealizeEffects
  RealizePublication GraphHandles GraphIndicator GraphRoots GraphReplies CountedGraph
  DictionaryState DictionaryCount ContainerAllocation.

Section Construction.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Local Notation state := (dictionary_world Id).
  Local Notation store := (dictionary_store γ η κ).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Variable failed : Id.
  Local Notation hold := (root γ).
  Local Notation receive := (graph_handle γ).
  Local Notation denote := (@eq (option Id)).
  Local Notation res := (api_result Id Id).

  Definition resources (_ : state) := hold failed.
  Definition count := counted γ η κ δ resources.
  Definition runtime w err := (∃ rs, count w rs err)%I.
  Local Notation extra := (table_resources η κ resources).
  Local Notation make := (build γ η κ (Id:=Id) (Σ:=Σ)).
  Local Notation reply := (graph_reply γ δ (@Some Id)).
  Local Notation owned r := (reply_root γ (@Some Id) r).
  Local Notation roots rs r := (with_return (@Some Id) rs r).

  Context {A : Type}.
  Variable describe : state -> A -> option (plan Id).
  Local Notation pick := (read_dictionary γ η κ (selected describe)).
  Local Notation out := (answer describe failed).
  Local Notation next := (after describe).

  (* The ordinary public contract hides table-write authority. The
     stronger construction rule keeps each new record's permission. *)
  Definition receipt (w : state) (a : A) :=
    match selected describe w a with
    | Some b => shapes γ η κ (jobs b)
    | None => emp%I
    end.

  Definition assemble : binding Σ A res.
  Proof.
    refine {| run := λ a Φ, run pick a (λ chosen, match chosen with
      | Some b => run make (jobs b) (λ _, Φ (Returned (address (result b))))
      | None => Φ (Raised failed)
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand pick with "H"). iIntros ([b|]) "H".
    - iApply (run_wand make with "H"). iIntros (_) "H". by iApply "Hk".
    - by iApply "Hk".
  Defined.

  Definition construct := loan_binding assemble reply.
  Definition publish := publish_binding construct publish_logical.
  Definition entry := owned_binding (E:=Id) denote receive publish.

  Lemma realize_assemble : realizable assemble.
  Proof.
    iIntros (a Φ) "H".
    iMod (realize_read_dictionary γ η κ (selected describe) a _ with "H") as ([b|]) "H".
    - iMod (realize_build γ η κ (jobs b) _ with "H") as (_) "H".
      by iExists (Returned (address (result b))).
    - by iExists (Raised failed).
  Qed.

  Lemma realize_construct : realizable construct.
  Proof. apply realize_loan; [apply realize_assemble|apply realize_graph_reply]. Qed.
  Lemma realize_publish : realizable publish.
  Proof. apply realize_publication; [apply realize_construct|apply realize_logical]. Qed.
  Lemma realize_entry : realizable entry.
  Proof. apply realize_owned, realize_publish. Qed.

  Lemma reserve_live w rs err :
    count w rs err -∗ ⌜live (heap w) failed⌝.
  Proof.
    rewrite /count storage. iIntros "(Hs & _ & Hfailed)".
    by iApply (dictionary_root_live with "Hs Hfailed").
  Qed.

  Lemma assemble_ok w rs a :
    count w rs None -∗
    run assemble a (λ r, ⌜r = out w a⌝ ∗ receipt w a ∗ count (next w a) rs None)%I.
  Proof.
    iIntros "Hw".
    iApply (inspect γ η κ δ resources (selected describe) a w rs None with "Hw").
    iIntros "Hw". rewrite /receipt /answer.
    destruct (selected describe w a) as [b|] eqn:Hpick.
    - rewrite /count !storage. iDestruct "Hw" as "[Hs Hrest]".
      iApply (run_build γ η κ (jobs b) w (next w a) _
        _ (selected_ready describe w a b Hpick) with "Hs").
      iIntros "Hs Hfacts". rewrite storage. iFrame "Hs Hfacts". iSplit; first done. done.
    - rewrite /selected in Hpick. rewrite /after.
      destruct (choose describe w a) as [[b last]|]; first discriminate.
      by iFrame.
  Qed.

  Lemma construct_ok w rs a :
    count w rs None -∗ run construct a (λ r,
      ⌜r = out w a⌝ ∗ receipt w a ∗ owned r ∗
      count (next w a) (roots rs r) (pending r))%I.
  Proof.
    iIntros "Hw". iPoseProof (assemble_ok w rs a with "Hw") as "H".
    iApply (run_wand assemble with "H"). iIntros (r) "(-> & Hfacts & Hw)".
    iDestruct (reserve_live with "Hw") as %Hfailed.
    have Hlive : ∀ x, reply_target Some (out w a) = Some x -> live (heap (next w a)) x.
    { intros x. destruct (out w a) as [obj|e] eqn:Hr.
      - intros [= <-]. exact (result_live _ _ _ _ _ Hr).
      - intros [= <-]. rewrite /answer in Hr. destruct (selected describe w a);
          first discriminate. by injection Hr as <-. }
    iPoseProof (counted_reply γ δ heap extra (@Some Id) (next w a) rs (out w a)
      Hlive with "Hw") as "H".
    iApply (run_wand reply with "H"). iIntros (r) "(-> & Hr & Hw)". by iFrame.
  Qed.

  Lemma run_entry a w :
    runtime w None -∗ run_effect runtime entry a (allocate describe failed a) w (λ _ _, emp).
  Proof.
    iIntros "Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (construct_ok w rs a with "Hw") as "H".
    iApply (run_wand construct with "H"). iIntros (r) "(-> & _ & Hr & Hw)".
    iExists (out w a). iSplitL "Hr".
    - destruct (out w a) as [obj|e]; last done. iExists obj. by iFrame.
    - iExists (next w a). iSplit; first done. iSplit; first done. by iExists _.
  Qed.

  Lemma perform a w rs :
    count w rs None ==∗
    receipt w a ∗ owned (out w a) ∗ count (next w a) (roots rs (out w a)) (pending (out w a)).
  Proof.
    iIntros "Hw". iPoseProof (construct_ok w rs a with "Hw") as "H".
    iMod (realize_construct a _ with "H") as (r ->) "H". by iFrame.
  Qed.

  Lemma success a w rs b later :
    describe w a = Some b -> prepare w (jobs b) = Some later ->
    let result_id := address (result b) in
    count w rs None ==∗ shapes γ η κ (jobs b) ∗ hold result_id ∗
      count later (rs ⊎ {[+ result_id +]}) None.
  Proof.
    iIntros (Hdesc Hplan result_id) "Hw".
    have Hchoice := proj2 (choice describe w a b later) (conj Hdesc Hplan).
    iMod (perform a w rs with "Hw") as "H".
    iEval (rewrite /receipt /answer /selected /after Hchoice) in "H". done.
  Qed.

  Lemma exhausted a w rs :
    choose describe w a = None -> count w rs None ==∗ count w rs (Some failed).
  Proof.
    iIntros (Hempty) "Hw".
    iMod (perform a w rs with "Hw") as "(_ & _ & Hw)".
    iEval (rewrite /answer /selected /after Hempty) in "Hw". done.
  Qed.
End Construction.
