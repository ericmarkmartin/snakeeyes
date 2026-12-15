From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Collections.
From SnakeEyes.Iris Require Import Contract Effects CollectionCall.

Section Collections.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable model : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable input : H -> option O -> iProp Σ.

  Definition collect_spec op :=
    collection_spec runtime receiver (allowed model op) (collect_call model op).
  Definition dict_new_spec (entry : binding Σ unit (api_result O E)) : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      run_effect runtime entry tt (dict_new_call model) w (λ _ _, emp))%I.
  Definition dictionary w x := ∃ pairs, entries model w x = Some pairs.
  Definition dict_clear_spec :=
    clear_spec runtime receiver dictionary (clear_dict model).
  Definition set_new_spec frozen :=
    unary_spec runtime input (set_call model frozen).

  (* Materializing an exact tuple as a tuple returns another reference
     to the same object. It can be used without changing the world. *)
  Lemma run_reuse_tuple entry p x w :
    exact_array model TuplePayload w x = true ->
    collect_spec SequenceTuple entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned x⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hexact) "#Hapi Hp Hw".
    iApply (run_wand with "(Hapi [//] Hp Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hp Hw]".
    destruct (reuse_tuple model _ _ _ _ Hexact Hstep) as [-> ->]. by iFrame.
  Qed.

  (* An exact mapping uses dictionary storage. The source entries are
     read at the snapshot selected by materialize, including reentry. *)
  Lemma run_mapping_exact what entry p x w :
    exact_dict model w x = true ->
    collect_spec (Project Mapping what) entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (unary_post runtime receiver (collect_call model (Project Dict what)) p x w).
  Proof.
    iIntros (Hexact) "#Hapi Hp Hw".
    iApply (run_wand with "(Hapi [//] Hp Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hp Hw]". iExists after. iFrame.
    iPureIntro. by rewrite /collect_call /select_route Hexact in Hstep.
  Qed.

  Lemma run_clear_lookup what clear keys p x w :
    dictionary w x ->
    dict_clear_spec clear -∗ collect_spec (Project Mapping what) keys -∗
    receiver p x -∗ runtime w None -∗
    run clear p (λ _, run keys p (unary_post runtime receiver
      (cleared (collect_call model (Project Mapping what)) (clear_dict model)) p x w)).
  Proof.
    intros Hd. exact (run_after_clear runtime receiver (allowed model (Project Mapping what))
      (collect_call model (Project Mapping what)) dictionary (clear_dict model)
      clear keys p x w Hd (λ _ _, I)).
  Qed.
End Collections.
