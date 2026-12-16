From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Truth Condition Indexed
  SequenceStorage GraphCollection GraphSigned GraphSize GraphTruth ResolvedTruth.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Condition.
From SnakeEyes.Palladium Require Import Language TruthTest Select.
From SnakeEyes.CAPI Require Import Unary Binary Reference Truth Size.
Require SnakeEyes.CAPI.Construction.
From SnakeEyes.CPython Require Import TruthCode TruthOps TruthDispatch Truth SizeDispatch Size
  ReferenceCode ReferenceWrappers Increment Retain.
From SnakeEyes.Examples.Length Require Import Code Proof Condition ConditionTrace
  SelectionDispatch ResolvedTruth.

Local Notation maximum := (max_int ssize_t).

Section Clients.
  Context `{Countable Id, !refinedcG Σ}.
  Variable cfg : collection_config Id.
  Local Notation state := (queue_state Id).
  Variable sq : sequence_model state Id Id maximum.
  Variable has_mapping : state -> Id -> bool.
  Variable mapping_count : Id -> effect state (length_value maximum) Id.
  Variable singleton : Id -> option bool.
  Variable has_bool : state -> Id -> bool.
  Variable invoke_bool : Id -> effect state bool Id.
  Variable bool_code : addr.
  Variable size_code : size_slot -> addr.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation slots := (GraphTruth.slots cfg maximum sq has_mapping singleton has_bool).
  Local Notation bool_method := (GraphTruth.predicate invoke_bool).
  Local Notation methods := (GraphTruth.measure cfg maximum sq has_mapping mapping_count).
  Local Notation ask := (ask_truth slots bool_method methods).
  Local Notation lookup := (GraphSize.lookup cfg maximum sq has_mapping ObjectSize).
  Local Notation missing := (unavailable cfg ObjectSize).
  Local Notation invoke := (GraphSize.invoke cfg maximum sq mapping_count).
  Local Notation action := (guarded (ask tt) (length_call maximum lookup missing invoke)).
  Local Notation loan := (Construction.loan receiver).
  Local Notation test := (truth_spec slots bool_method methods runtime receiver IsTrue).
  Local Notation count := (size_spec lookup missing invoke runtime receiver).
  Local Notation handlers :=
    (length_entries cfg sq has_mapping mapping_count size_code runtime receiver).

  (* One set of physical slot contracts services both entry points. *)
  Definition truth_resources tenv truth : iProp Σ :=
    (tables cfg sq has_mapping singleton has_bool bool_code size_code runtime receiver tenv ∗
     ResolvedTruth.predicate cfg sq has_mapping singleton has_bool invoke_bool bool_code
       runtime receiver ∗
     fntbl_entry truth (truth_body tenv) ∗
     fntbl_entry (type_api tenv) TruthCode.impl_Py_TYPE)%I.

  Definition size_resources senv size : iProp Σ :=
    (requirements cfg sq has_mapping mapping_count size_code runtime receiver senv ∗
     exports ObjectSize false senv size size)%I.

  Definition promotion copy : iProp Σ :=
    (promote_code copy ∗ argument_counts runtime receiver owned)%I.

  Lemma link_truth tenv truth :
    truth_resources tenv truth -∗ handlers -∗ test truth.
  Proof.
    iIntros "(Htable & Hpredicate & Htruth & Htype) Hslots".
    iApply (export_truth cfg sq has_mapping mapping_count singleton has_bool invoke_bool
      bool_code size_code runtime receiver tenv IsTrue truth truth
      with "Htable Hpredicate Hslots Htruth Htype []"). done.
  Qed.

  Lemma link_pair tenv senv truth size :
    truth_resources tenv truth -∗ size_resources senv size -∗ test truth ∗ count size.
  Proof.
    iIntros "Ht [#Hdeps Hexports]".
    iPoseProof "Hdeps" as "(_ & #Hslots & _)".
    iSplitL "Ht"; first by iApply (link_truth tenv truth with "Ht Hslots").
    iApply (export_size cfg sq has_mapping mapping_count size_code runtime receiver
      senv ObjectSize false size size with "Hdeps Hexports").
  Qed.

  Lemma link_copy copy : promotion copy -∗ newref_spec runtime receiver owned copy.
  Proof.
    iIntros "[Hcode Hcounts]".
    iDestruct "Hcode" as (helper inc) "(Hentry & Hhelper & Hinc)".
    by iApply (wp_Py_NewRef runtime receiver owned copy helper inc
      with "Hentry Hhelper Hinc Hcounts").
  Qed.

  Context {F : Type}.
  Variable callback : F -> runtime_action state Id unit.
  Variable payload : Z -> runtime_action state Id Id.
  Variable exception : state -> Id -> Prop.
  Local Notation model := (RuntimeModel maximum lookup missing invoke callback payload exception).

  Lemma wp_guarded_graph tenv senv client truth size p x w :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    truth_resources tenv truth -∗ size_resources senv size -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ∃ k out after,
      ⌜action x w out after ∧ guard_trace model ask x w k out after⌝ ∗
      ⌜val_to_Z v ssize_t = Some (encode_result id (-1) out).1⌝ ∗
      receiver p x ∗ runtime after (pending out) }}.
  Proof.
    iIntros "Hfn Htruth Hsize Hp Hw".
    iDestruct (link_pair with "Htruth Hsize") as "[Ht Hs]".
    iPoseProof (wp_guard slots bool_method methods runtime receiver lookup missing invoke
      client truth size p x w with "Hfn Ht Hs Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after Hrun) "H".
    destruct (proj2 (guard_exists model ask x w out after) Hrun) as [k Htrace].
    iExists k,out,after. by iFrame.
  Qed.

  Local Notation selected how p q r :=
    (match r with Returned b => pick how p q b | Raised _ => NULL_loc end).

  (* The evidence for the two arguments may be the very same loan.
     The selected pointer is exact, including on the error path. *)
  Lemma wp_operand_graph tenv how client truth copy frame p q x y w :
    Iris.Condition.lends loan frame p x -> Iris.Condition.lends loan frame q y ->
    fntbl_entry client (operand_body how truth copy) -∗
    truth_resources tenv truth -∗ handlers -∗ promotion copy -∗
    frame -∗ runtime w None -∗
    WP call_pair client p q {{ v, ∃ r after,
      ⌜ask tt x w r after ∧
        operand_trace model ask tt how x y w (select_steps r) (Condition.chosen how x y r) after⌝ ∗
      ⌜val_to_loc v = Some (selected how p q r)⌝ ∗ frame ∗
      new_ref_result runtime owned (Condition.chosen how x y r) after v }}.
  Proof.
    iIntros (Hl Hr) "Hfn Htruth Hslots Hcopy Hframe Hw".
    iPoseProof (link_truth with "Htruth Hslots") as "Ht".
    iPoseProof (link_copy with "Hcopy") as "Hc".
    iPoseProof (wp_select slots bool_method methods runtime receiver owned how client truth
      copy frame p q x y w Hl Hr with "Hfn Ht Hc Hframe Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r after [Hask _]) "H".
    iExists r,after. iFrame. iPureIntro. split; first done. by apply operand_known.
  Qed.
End Clients.
