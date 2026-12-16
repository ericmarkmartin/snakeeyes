From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Objects Indexed Construction
  SequenceStorage BuilderProfile BuildValue BuildFormat BuildTags ObjectBuild.
From SnakeEyes.Iris Require Import Contract Effects ArgumentList EffectConsequence Ownership
  Loan LoanList CoveredLoans Publication ObjectCall Methods Realization RealizeEffects
  RealizeResult BuildValue PackState ObjectInput ObjectReserve ObjectBuild.

Section Decoder.
  Context {Σ : gFunctors} {Handle Id V : Type}.
  Variable read : binding Σ Handle Id.
  Variable worker : binding Σ (grouping * list (ownership * Id)) V.

  (* Only supported formats of the correct arity enter the service.
     Decoding the format fixes ownership of every input word. *)
  Definition decode : binding Σ (text * list Handle) V.
  Proof.
    refine {| run := λ q Φ, match parse q.1 with
      | Some (how,tags) => (⌜length q.2 = length tags⌝ ∗
          run (list_binding read) q.2 (λ xs, run worker (how,combine tags xs) Φ))%I
      | None => False%I
      end |}.
    iIntros (q Φ Ψ). destruct (parse q.1) as [[how tags]|]; last by iIntros "[]".
    iIntros "[$ H] Hk". iApply (run_wand with "H"). iIntros (xs) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_decode :
    realizable read -> realizable worker -> realizable decode.
  Proof.
    iIntros (Hread Hworker [s args] Φ). rewrite /decode /=.
    destruct (parse s) as [[how tags]|]; last by iIntros "[]".
    iIntros "[_ H]". iMod (realize_list_binding read Hread args _ with "H") as (xs) "H".
    by iApply Hworker.
  Qed.

  Lemma decode_inputs how s (args : list (ownership * (Handle * Id))) Φ :
    accepts how args.*1 s ->
    run (list_binding read) args.*2.*1
      (λ xs, run worker (how,combine args.*1 xs) Φ) -∗
    run decode (s,args.*2.*1) Φ.
  Proof.
    intros Hs. rewrite /decode /= (proj2 (parse_exact _ _ _) Hs).
    iIntros "$". iPureIntro. by rewrite !length_fmap.
  Qed.
End Decoder.

Section Service.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)} {Handle V P : Type}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Local Notation runtime := (state policy γ η ρ empty none system).
  Local Notation profile := (model policy empty none system).
  Local Notation hold := (root γ).
  Local Notation make := (construct policy γ η ρ empty none).
  Variable receive move : Handle -> Id -> iProp Σ.
  Variable read : binding Σ Handle Id.
  Variable give : binding Σ (api_result Id Id) V.
  Variable denotes : V -> option P -> Prop.
  Variable owns : P -> Id -> iProp Σ.
  Local Notation read_api := (loan_spec runtime receive hold read).
  Local Notation give_api := (publication_spec runtime hold denotes owns give).
  Definition raw := decode read (publish_binding make give).
  Definition entry := owned_binding (E:=Id) denotes owns raw.
  Definition certified how args : effect (sequence_world Id) Id Id :=
    λ w out after, BuildValue.build profile how args w out after ∧
      execution policy empty none how args w out after.

  Lemma realize_raw : realizable read -> realizable give -> realizable raw.
  Proof.
    intros Hread Hgive. apply realize_decode; first done.
    apply realize_publication; [apply realize_construct|done].
  Qed.

  Lemma realize_entry :
    realizable read -> realizable give ->
    realizes_with entry (λ out, ∃ v, result_reference denotes owns out v)%I.
  Proof. intros Hread Hgive. by apply realize_reference, realize_raw. Qed.

  Theorem run_objects s how args loans w :
    accepts how args.*1 s -> covers loans (inputs Retain args) ->
    handover γ receive move -∗ read_api -∗ give_api -∗
    borrowed_list receive loans -∗ borrowed_list move (inputs Transfer args) -∗
    runtime w None -∗
    run_effect runtime entry (s,args.*2.*1) (certified how (tagged_map snd args)) w
      (λ _ _, borrowed_list receive loans).
  Proof.
    iIntros (Hs Hcover) "#Hmove #Hread #Hgive Hl Hm Hw".
    iApply (decode_inputs read (publish_binding make give) how s args _ Hs).
    iPoseProof (resolve_inputs γ receive move runtime read (λ w, Objects.live (sequence_heap w))
      args loans w Hcover with "Hmove Hread [] Hl Hm Hw") as "H"; first iApply state_live.
    iApply (run_wand (list_binding read) with "H").
    iIntros (xs) "(%Hxs & Hl & Hm & [Hw Hr])". destruct Hxs as [-> Hlive].
    iDestruct (empty_contents with "Hw") as %Hempty.
    iDestruct (known_class with "Hw") as %Hclass.
    have Hitems : items_live w (tagged_map snd args).*2.
    { rewrite tagged_items. exact (proj1 (Forall_forall _ _) Hlive). }
    rewrite combine_tags.
    iApply (publish_run runtime hold denotes owns make give (how,tagged_map snd args)
      (certified how (tagged_map snd args)) w (λ _ _, borrowed_list receive loans) with "Hgive").
    iApply (run_effect_frame with "Hl").
    iPoseProof (construct_spec policy γ η ρ empty none system how _ _ Hitems
      with "Hm [Hw Hr]") as "H"; first by iFrame.
    iApply (run_effect_weaken with "H"). intros out after Hstep. split; last done.
    exact (refines_build policy empty none system how _ _ _ _ Hempty Hclass Hitems Hstep).
  Qed.

  Theorem implements_build :
    handover γ receive move -∗ read_api -∗ give_api -∗
    build_spec profile runtime receive move
      (λ s how tags, ⌜accepts how tags s⌝)
      (λ vs args, ⌜vs = args⌝) entry.
  Proof.
    iIntros "#Hmove #Hread #Hgive !>" (s vs how args loans w Hcover) "%Hs -> Hl Hm Hw".
    iPoseProof (run_objects s how args loans w Hs Hcover
      with "Hmove Hread Hgive Hl Hm Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (after [Hstep _]) "[Hl Hw]".
    iExists after. by iFrame.
  Qed.
End Service.
