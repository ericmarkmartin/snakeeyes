From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Refinement SlotProgram MethodEffect MethodRules Analysis Infer AbstractCalls InferSound
  MethodInfer InferAdequacy Safety Named Initialization.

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
  Local Notation step_post next r :=
    (bind_post active (λ _, next) (covers r) (post r)).
  Local Notation op := (operation_typed γ δ objects aux (size_action active)).
  Implicit Types (info : facts) (d : nat) (items : list Id).

  Lemma current_method d items info k w :
    known_slot info = Some k ->
    core w None -∗ evidence (context d items info) w -∗ ⌜effective_slot w x = Some k⌝.
  Proof.
    intros Hknown. rewrite alias_permission Hknown. iIntros "Hw [Hseq %Hslot]".
    iDestruct (observe_sequence with "Hw Hseq") as %[Hvalid Hrow].
    destruct (class_from_payload _ _ _ _ _ Hvalid Hrow) as (record & Hd & Hclass).
    iPureIntro. by rewrite /effective_slot Hd Hclass.
  Qed.

  Lemma implemented_read d items info k f answer :
    known_slot info = Some k -> implementations k = Some (f,answer) ->
    allowed family f = true ->
    op (context d items info) x
      (step_post (context d (next_items f x items) (update_facts mode f info))
        (method_report limit f answer)).
  Proof.
    intros Hknown Hentry Hallow.
    eapply (method_operation base fault implementations γ objects aux (raise_fault _ _ _)
      _ x _ k f answer); [by intros w; apply current_method|done|].
    intros token. rewrite /method_report. destruct (always_aborts f) eqn:Hstop.
    { destruct f; try discriminate. apply typed_by_update. iIntros (w) "Hx Hw _". iSplit.
      { iPureIntro. by exists (Raised fault), w. }
      iIntros (out after [-> ->]). iMod (raise_fault with "Hw") as "Hw". by iFrame. }
    eapply operation_evidence.
    - exact (call_abstract limit fault γ η token x header mode f d family items info
        (scalar_report limit answer) Hallow).
    - done.
    - intros after [[]|e]; last done.
      have Hresult := included_result fault _ _ _ (added_error (may_raise f) _)
        (scalar_report_sound limit fault answer).
      rewrite /method_result /raw_method_result.
      change (maximum base) with limit.
      destruct (convert_scalar limit fault (Returned answer)) as [n|e]; by iIntros "H"; iFrame.
  Qed.

  Lemma method_effect_correct d items info f measured :
    predicts_count items (stored_count info) ->
    method_effect limit family implementations info = Some (f,measured) ->
    op (context d items info) x
      (step_post (context d (next_items f x items) (update_facts mode f info)) measured).
  Proof.
    intros Hcount. rewrite /method_effect.
    destruct (known_slot info) as [k|] eqn:Hknown; last discriminate.
    destruct (implementations k) as [[g answer]|] eqn:Hentry.
    - destruct (allowed family g) eqn:Hallow; last discriminate.
      intros [= <- <-]. by eapply implemented_read.
    - intros [= <- <-]. have -> : update_facts mode Keep info = info by destruct mode, info.
      eapply (fallback_operation base fault implementations).
      + iIntros (w) "Hw Henv".
        iDestruct (current_method _ _ _ _ _ Hknown with "Hw Henv") as %Hslot.
        iPureIntro. intros key Hkey. change (effective_slot w x = Some key) in Hkey.
        rewrite Hslot in Hkey. by injection Hkey as <-.
      + intros token. by apply primitive_operation.
  Qed.

  Theorem method_read_correct :
    read_correct limit fault γ η δ x header family (invoke_length active)
      (method_read mode limit family implementations).
  Proof.
    intros d items info changed measured Hcount. rewrite /method_read.
    destruct (method_effect _ _ _ _) as [[f r]|] eqn:Hstep; last discriminate.
    intros [= <- <-]. exists (next_items f x items). split; first by apply update_count.
    by apply method_effect_correct.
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
  Variable implementations : length_slot -> option (hook * Z).
  Local Notation model := (effectful_methods (sequence_model limit fault) fault implementations).
  Local Notation machine := (named_machine (Name := Name) model).
  Local Notation start := (sequence_start h x header family items).
  Local Notation info := (starting_facts items).

  Hypothesis closed : heap_closed h.
  Hypothesis receiver : object_at h x (sequence_record header (Published family items)).
  Hypothesis reserved : live h fault.

  Theorem method_report_sound body r (φ : outcome Id -> Prop) :
    inspect_methods mode limit family implementations name info body = Some r ->
    (∀ out, admits fault r out -> φ out) ->
    adequate (Λ := machine) NotStuck (NamedFrame [(name,x)] [] body) (start,None)
      (λ out σ, φ out ∧ exit_valid objects out σ).
  Proof.
    apply (named_with_sound mode limit fault h x header family items name
      closed receiver reserved (invoke_length model) (method_read mode limit family implementations)).
    intros γ η δ. apply method_read_correct.
  Qed.

  Corollary check_methods_sound body value :
    check_methods mode limit family implementations name info body value = true ->
    adequate (Λ := machine) NotStuck (NamedFrame [(name,x)] [] body) (start,None)
      (λ out σ, out = Returned value ∧ exit_valid objects out σ).
  Proof.
    unfold check_methods. destruct (inspect_methods _ _ _ _ _ _ _) as [r|] eqn:Hr; last discriminate.
    intros Hvalue. eapply method_report_sound; first exact Hr.
    intros out Hout. by eapply proves_value_sound.
  Qed.
End Adequacy.
