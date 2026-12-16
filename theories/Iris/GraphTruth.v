From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Truth
  Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphSlot
  GraphSigned GraphSize GraphTruth.
From SnakeEyes.Iris Require Import Contract Effects Ownership Publication Realization RealizeEffects
  Truth GraphList GraphSize StoredTruth.

Section Truth.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable m : Z.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation hold := (root γ).
  Local Notation loan := (logical_handle hold).
  Local Notation count := (length_value m).
  Local Notation handler A := (binding Σ Id (api_result A Id)).

  Variable sq : sequence_model state Id Id m.
  Variable has_mapping : state -> Id -> bool.
  Variable mapping_count : Id -> effect state count Id.
  Variable singleton : Id -> option bool.
  Variable has_bool : state -> Id -> bool.
  Variable invoke_bool : Id -> effect state bool Id.
  Variable run_sequence run_mapping : handler count.
  Variable run_bool : handler bool.
  Local Notation slots := (GraphTruth.slots cfg m sq has_mapping singleton has_bool).
  Local Notation choice := (truth_choice slots).
  Local Notation predicate := (GraphTruth.predicate invoke_bool).
  Local Notation measure := (GraphTruth.measure cfg m sq has_mapping mapping_count).
  Local Notation action :=
    (GraphTruth.truth cfg m sq has_mapping mapping_count singleton has_bool invoke_bool).
  Local Notation sizeof :=
    (GraphSize.read cfg m γ η δ ζ sq has_mapping run_sequence run_mapping).
  Local Notation sequence_spec := (GraphSize.sequence_spec cfg m γ η δ ζ sq run_sequence).
  Local Notation mapping_spec :=
    (GraphSize.mapping_spec cfg m γ η δ ζ has_mapping mapping_count run_mapping).

  (* The domain of a boolean callback excludes exact built-ins and
     singleton fast paths. No call to a hidden method is required. *)
  Definition predicate_spec : iProp Σ :=
    (□ ∀ x w, ⌜family cfg w x = None ∧ singleton x = None ∧ has_bool w x = true⌝ -∗
      hold x -∗ active w None -∗ run_effect active run_bool x (invoke_bool x) w
        (λ _ _, hold x))%I.

  Definition predicates tag : handler bool :=
    match tag with
    | Immediate b => pure_binding (λ _, b)
    | Predicate => run_bool
    | Via _ => pure_binding (λ _, false)
    end.

  Definition lengths tag : handler count :=
    match tag with Via p => sizeof p | _ => sizeof ObjectSize end.

  Definition read := StoredTruth.dispatch active slots predicates lengths.

  Lemma realize_read :
    realizable run_sequence -> realizable run_mapping -> realizable run_bool -> realizable read.
  Proof.
    intros Hsq Hmp Hbool.
    have Hlength : forall p, realizable (sizeof p) :=
      λ p, GraphSize.realize_read cfg m γ η δ ζ sq has_mapping run_sequence run_mapping p Hsq Hmp.
    apply (StoredTruth.realize_dispatch active slots predicates lengths).
    - intros [b| |p]; [apply realize_pure|exact Hbool|apply realize_pure].
    - by intros [b| |p]; apply Hlength.
  Qed.

  Lemma boolean_service :
    predicate_spec -∗
    □ ∀ s, selected_spec active loan choice (Some (BoolSlot s)) (predicate s) (predicates s).
  Proof.
    iIntros "#Hbool !>" (s). iIntros "!>" (p x w Hroute) "[-> Hx] Hw".
    injection Hroute as Hroute.
    apply (chooses_bool cfg m sq has_mapping singleton has_bool) in Hroute
      as [Hkind [(b & Hsingleton & ->)|(Hsingle & Henabled & ->)]].
    - iExists w. iSplit; first done. by iFrame.
    - iPoseProof ("Hbool" $! x w with "[] Hx Hw") as "H"; first done.
      iApply (run_wand run_bool with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hout) "[Hx Hw]". iExists after. by iFrame.
  Qed.

  (* Reusing a protocol-specific size service is sound here because
     the selector is pure and no callback runs before the service. *)
  Lemma length_service :
    sequence_spec -∗ mapping_spec -∗
    □ ∀ s, selected_spec active loan choice (Some (LengthSlot s)) (measure s) (lengths s).
  Proof.
    iIntros "#Hsq #Hmp !>" (s). iIntros "!>" (p x w Hroute) "Hx Hw".
    injection Hroute as Hroute.
    apply (chooses_length cfg m sq has_mapping singleton has_bool) in Hroute
      as [_ [[_ ->]|(_ & _ & ->)]].
    - iPoseProof (GraphSize.size_contract cfg m γ η δ ζ sq has_mapping mapping_count
        run_sequence run_mapping MappingSize with "Hsq Hmp") as "#H".
      by iApply ("H" with "Hx Hw").
    - iPoseProof (GraphSize.size_contract cfg m γ η δ ζ sq has_mapping mapping_count
        run_sequence run_mapping SequenceSize with "Hsq Hmp") as "#H".
      by iApply ("H" with "Hx Hw").
  Qed.

  Lemma contract :
    sequence_spec -∗ mapping_spec -∗ predicate_spec -∗
    generic_truth_spec slots predicate measure active loan read.
  Proof.
    iIntros "Hsq Hmp Hbool".
    iApply (StoredTruth.contract active slots predicates lengths hold predicate measure
      with "[Hbool] [Hsq Hmp]").
    - by iApply (boolean_service with "Hbool").
    - by iApply (length_service with "Hsq Hmp").
  Qed.

  Lemma execute x w answer after :
    realizable run_sequence -> realizable run_mapping -> realizable run_bool ->
    effect_at (action x) w answer after ->
    sequence_spec -∗ mapping_spec -∗ predicate_spec -∗ hold x -∗ active w None ==∗
    hold x ∗ active after (pending answer).
  Proof.
    iIntros (Hsq Hmp Hbool Hstep) "Hs Hm Hb Hx Hw".
    iPoseProof (contract with "Hs Hm Hb") as "#Hapi".
    iPoseProof ("Hapi" $! x x w with "[Hx] Hw") as "H"; first by iFrame.
    iMod (realize_read Hsq Hmp Hbool x _ with "H") as (out last Hout) "[[_ Hx] Hw]".
    destruct (proj1 (Hstep out last) Hout) as [-> ->]. by iFrame.
  Qed.
End Truth.
