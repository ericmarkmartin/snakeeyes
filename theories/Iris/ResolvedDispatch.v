From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Truth
  Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphSlot
  GraphSigned GraphSize GraphTruth ResolvedTruth.
From SnakeEyes.Iris Require Import Contract Effects Ownership Publication Realization RealizeEffects
  Truth GraphList GraphSize GraphMeasure StoredTruth GraphTruth ResolvedTruth.

Section Resolution.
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
  Local Notation predicate := (GraphTruth.predicate invoke_bool).
  Local Notation measure := (GraphTruth.measure cfg m sq has_mapping mapping_count).
  Local Notation action :=
    (GraphTruth.truth cfg m sq has_mapping mapping_count singleton has_bool invoke_bool).
  Local Notation sequence_spec := (GraphSize.sequence_spec cfg m γ η δ ζ sq run_sequence).
  Local Notation mapping_spec :=
    (GraphSize.mapping_spec cfg m γ η δ ζ has_mapping mapping_count run_mapping).


  Local Notation available := (ResolvedTruth.slots cfg m sq has_mapping singleton has_bool).
  Local Notation methods :=
    (GraphSize.handlers cfg m γ η δ ζ run_sequence run_mapping).
  Local Notation predicate_spec :=
    (GraphTruth.predicate_spec cfg γ η δ ζ singleton has_bool invoke_bool run_bool).

  (* Select the method itself from the owned graph, once. Calling
     this handler no longer needs a second suite lookup. *)
  Definition predicates (t : target) : handler bool :=
    match t with
    | inl tag => GraphTruth.predicates run_bool tag
    | inr _ => run_bool
    end.

  Definition lengths (t : target) : handler count :=
    match t with
    | inl _ => run_sequence
    | inr slot => methods slot
    end.

  Definition read := StoredTruth.dispatch active available predicates lengths.

  Lemma realize_read :
    realizable run_sequence -> realizable run_mapping -> realizable run_bool -> realizable read.
  Proof.
    intros Hsq Hmp Hbool.
    apply (StoredTruth.realize_dispatch active available predicates lengths).
    - intros [[b| |p]|s]; [apply realize_pure|exact Hbool|apply realize_pure|exact Hbool].
    - intros [tag|[k| |]]; [exact Hsq| |exact Hsq|exact Hmp].
      exact (realize_measure cfg γ η δ ζ m k).
  Qed.

  Lemma contract :
    sequence_spec -∗ mapping_spec -∗ predicate_spec -∗
    generic_truth_spec slots predicate measure active loan read.
  Proof.
    iIntros "Hsq Hmp Hbool".
    iApply (ResolvedTruth.implement cfg m sq has_mapping mapping_count singleton has_bool
      invoke_bool active loan predicates lengths ltac:(intros; done) read with "[] [Hbool] [Hsq Hmp]").
    - iApply StoredTruth.forward.
    - iPoseProof (GraphTruth.boolean_service cfg m γ η δ ζ sq has_mapping singleton
        has_bool invoke_bool run_bool with "Hbool") as "#H".
      iIntros "!>" (p x w Hsel) "Hp Hw".
      injection Hsel as Hsel.
      iApply ("H" $! Predicate p x w with "[] Hp Hw").
      iPureIntro. exact (f_equal Some (proj1 (selected_bool cfg m sq has_mapping singleton
        has_bool w x Predicate) Hsel)).
    - iDestruct "Hsq" as "#Hsq". iDestruct "Hmp" as "#Hmp".
      iIntros "!>" (protocol s _).
      iPoseProof (GraphSize.selected_handlers cfg m γ η δ ζ sq has_mapping mapping_count
        run_sequence run_mapping protocol with "Hsq Hmp") as "#H".
      by iApply "H".
  Qed.

  Local Notation nested :=
    (GraphTruth.read cfg m γ η δ ζ sq has_mapping singleton has_bool
      run_sequence run_mapping run_bool).

  (* A continuation safe under one table read is also safe for the
     two-stage service. Supply the same runtime token to the second
     lookup before transferring control to the selected method. *)
  Lemma nested_read x Φ : run read x Φ -∗ run nested x Φ.
  Proof.
    iDestruct 1 as (w err t) "(Hw & %Ht & Hk)". injection Ht as <-.
    iExists w,err,(truth_choice slots w x). iFrame "Hw". iSplit; first done.
    iIntros "Hw".
    rewrite /truth_choice.
    destruct (select_truth (slots w x)) as [tag|tag|] eqn:Hsel.
    - have Hresolve := proj2 (selected_bool cfg m sq has_mapping singleton has_bool w x tag)
        Hsel.
      rewrite /ResolvedTruth.select in Hresolve. rewrite Hresolve. by iApply "Hk".
    - destruct (proj1 (chooses_length cfg m sq has_mapping singleton has_bool tag w x) Hsel)
        as [_ [[_ ->]|(_ & _ & ->)]].
      all: destruct (via cfg m sq has_mapping singleton has_bool w x _ Hsel)
        as (s & Hresolve & Hslot).
      all: rewrite /ResolvedTruth.select in Hresolve; rewrite Hresolve.
      all: iExists w,err,(Some s); iFrame "Hw"; iSplit;
        [iPureIntro; exact (f_equal Some Hslot)|done].
    - have Hresolve := proj2 (selected_default cfg m sq has_mapping singleton has_bool w x)
        Hsel.
      rewrite /ResolvedTruth.select in Hresolve. rewrite Hresolve. by iApply "Hk".
  Qed.
End Resolution.
