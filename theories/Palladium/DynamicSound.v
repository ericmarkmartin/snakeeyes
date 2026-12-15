From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Refinement SlotProgram MethodEffect MethodRules Analysis Infer AbstractCalls InferSound
  MethodInfer InferAdequacy MethodSound DynamicMethods Safety Named Initialization.

Section Sound.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable implementations : length_slot -> option (hook * Z).
  Local Notation base := (sequence_model limit fault).
  Local Notation active := (effectful_methods base fault implementations).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation context d xs info := (alias_context γ η x header d family xs info).
  Local Notation post r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation step_post next r := (bind_post active (λ _, next) (covers r) (post r)).
  Local Notation op := (operation_typed γ δ objects aux (size_action active)).
  Local Notation check := (typed_regs active γ δ objects aux).
  Local Notation known := (method_read mode limit family implementations).
  Local Notation cases := (read_unknown mode limit family implementations).
  Implicit Types (d : nat) (items : list Id) (w : sequence_state Id) (keys : list length_slot).

  (* The class map is part of the current world. Logical case analysis
     may refine which method is selected now, before any callback.
     A residual possibility can only use one of the remaining bodies. *)
  Definition slot_cases w keys :=
    ∀ k, slots w !! sequence_class header = Some k -> k ∉ keys -> implementations k = None.

  Definition pending_cases d items keys : environment Σ (sequence_state Id) Id :=
    match context d items (Facts None None) with
    | [] => []
    | (a,P) :: Γ => (a, λ w y, (⌜slot_cases w keys⌝ ∗ P w y)%I) :: Γ
    end.

  Lemma pending_names d items keys info :
    names (pending_cases d items keys) = names (context d items info).
  Proof.
    rewrite -(alias_identities γ η x header d family items (Facts None None) items info).
    by destruct d.
  Qed.

  Lemma pending_evidence d items keys w :
    evidence (pending_cases d items keys) w ⊣⊢
    ⌜slot_cases w keys⌝ ∗ published γ η x 1 header family items.
  Proof.
    have Heq : evidence (pending_cases d items keys) w ⊣⊢
        ⌜slot_cases w keys⌝ ∗ evidence (context d items (Facts None None)) w.
    { by destruct d; rewrite /pending_cases /evidence /= assoc. }
    rewrite Heq alias_permission. iSplit; [by iIntros "[$ [$ _]]"|by iIntros "[$ $]"].
  Qed.

  Lemma split_keys d items k keys n w :
    evidence (pending_cases d items (k::keys)) w -∗
      evidence (context d items (Facts n (Some k))) w ∨
      evidence (pending_cases d items keys) w.
  Proof.
    rewrite !pending_evidence alias_permission. iIntros "[%Hcases Hrow]".
    destruct (decide (slots w !! sequence_class header = Some k)) as [Hk|Hk].
    - iLeft. by iFrame.
    - iRight. iFrame. iPureIntro. intros key Hkey Hout.
      apply Hcases; first done. rewrite not_elem_of_cons. split; congruence.
  Qed.

  Lemma fallback_path d items n :
    predicts_count items n ->
    op (pending_cases d items []) x
      (step_post (context d items (Facts n None)) (measure limit (Facts n None))).
  Proof.
    intros Hcount. eapply (fallback_operation base fault implementations).
    - iIntros (w) "Hw Henv". iEval (rewrite pending_evidence) in "Henv".
      iDestruct "Henv" as "[%Hpossible Hrow]".
      iDestruct (observe_sequence with "Hw Hrow") as %[Hvalid Hentry].
      destruct (class_from_payload _ _ _ _ _ Hvalid Hentry) as (record & Hd & Hclass).
      iPureIntro. intros k Hkey. change (effective_slot w x = Some k) in Hkey.
      rewrite /effective_slot Hd Hclass in Hkey. apply Hpossible; [done|apply not_elem_of_nil].
    - intros token. eapply operation_evidence.
      + exact (primitive_operation limit fault γ η token x header family d items (Facts n None) Hcount).
      + intros w. rewrite pending_evidence alias_permission. by iIntros "[_ $]".
      + done.
  Qed.

  Theorem dynamic_read_correct keys :
    covers_table keys implementations ->
    paths_correct limit fault γ η δ x header family (invoke_length active)
      (dynamic_read mode limit family implementations keys).
  Proof.
    have Hsingle : paths_correct limit fault γ η δ x header family (invoke_length active)
        (one_read known) by apply one_path, method_read_correct.
    intros Hcomplete d items [n [k|]] zs body visit r Hcount Hread Hvisit.
    { exact (Hsingle d items (Facts n (Some k)) zs body visit r Hcount Hread Hvisit). }
    change (cases keys n visit = Some r) in Hread.
    eapply typed_pre with (Δ := pending_cases d items keys).
    { split; first by symmetry; apply pending_names.
      intros w. rewrite alias_permission pending_evidence. iIntros "[$ _]".
      iPureIntro. intros key _ Hout. by apply Hcomplete. }
    clear Hcomplete. induction keys as [|key rest IH] in r, Hread |- *.
    - exact (Hvisit _ _ _ _ r (pending_names d items [] _) Hcount
        (fallback_path d items n Hcount) Hread).
    - change (join_dispatch (one_read known (Facts n (Some key)) visit) (cases rest n visit) = Some r) in Hread.
      unfold join_dispatch in Hread.
      destruct (one_read known (Facts n (Some key)) visit) as [a|] eqn:Ha; last discriminate.
      destruct (cases rest n visit) as [b|] eqn:Hb; last discriminate.
      injection Hread as <-. destruct (covered_by_join a b) as [Hleft Hright].
      eapply TyCases with (A := True) (B := True)
        (L := context d items (Facts n (Some key))) (R := pending_cases d items rest).
      + apply pending_names.
      + by rewrite !(pending_names _ _ _ (Facts n None)).
      + iIntros (w) "Henv". iDestruct (split_keys d items key rest n w with "Henv") as "[H|H]".
        * iLeft. by iFrame.
        * iRight. by iFrame.
      + intros _. eapply weaken_inferred; first exact Hleft.
        eapply (Hsingle d items (Facts n (Some key)) zs body visit a Hcount Ha).
        intros Γ ys changed measured result Hnames Hys Hop Hnext.
        eapply Hvisit; [rewrite Hnames; apply alias_identities|exact Hys|exact Hop|exact Hnext].
      + intros _. eapply weaken_inferred; first exact Hright. by apply IH.
  Qed.
End Sound.

Section Adequacy.
  Context `{Countable Id, EqDecision Name}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable name : Name.
  Local Notation model rules := (effectful_methods (sequence_model limit fault) fault rules).
  Local Notation start := (sequence_start h x header family items).
  Local Notation info := (starting_facts items).

  Hypothesis closed : heap_closed h.
  Hypothesis receiver : object_at h x (sequence_record header (Published family items)).
  Hypothesis reserved : live h fault.

  Theorem dynamic_sound implementations keys body r (φ : outcome Id -> Prop) :
    covers_table keys implementations ->
    inspect_dynamic mode limit family implementations keys name info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (model implementations)) NotStuck
      (NamedFrame [(name,x)] [] body) (start,None) (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    intros Hcover. apply (named_paths_sound mode limit fault h x header family items name
      closed receiver reserved (invoke_length (model implementations))
      (dynamic_read mode limit family implementations keys)).
    intros γ η δ. by apply dynamic_read_correct.
  Qed.

  Corollary table_sound rows body r (φ : outcome Id -> Prop) :
    inspect_table mode limit family rows name info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := named_machine (model (table_lookup rows))) NotStuck
      (NamedFrame [(name,x)] [] body) (start,None) (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof. by apply (dynamic_sound _ _ _ _ _ (table_complete rows)). Qed.
End Adequacy.
