From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Objects SequenceStorage TuplePack BuildValue.
From SnakeEyes.Iris Require Import Contract Effects ArgumentList Ownership RootList SequenceStorage TuplePack.

Definition tagged_map {A B} (f : A -> B) (args : list (ownership * A)) :=
  (λ a, (a.1, f a.2)) <$> args.

Section Contract.
  Context {Σ : gFunctors} {W O E H F V : Type}.
  Variable m : build_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable format : F -> grouping -> list ownership -> iProp Σ.
  Variable source : V -> list H -> iProp Σ.
  Local Notation entry := (binding Σ (F * V) (api_result O E)).

  (* The same frame works for direct arguments or a copyable cursor.
     Only retained inputs have the right to reuse one witness. Every
     transfer needs an independent strong reference, even for aliases. *)
  Definition build_spec (api : entry) :=
    (□ ∀ f v how (args : list (ownership * (H * O))) loans w,
      ⌜covers loans (inputs Retain args)⌝ -∗
      format f how args.*1 -∗ source v args.*2.*1 -∗
      borrowed_list receiver loans -∗ borrowed_list owned (inputs Transfer args) -∗
      runtime w None -∗
      run_effect runtime api (f,v) (build m how (tagged_map snd args)) w
        (λ _ _, format f how args.*1 ∗ source v args.*2.*1 ∗
            borrowed_list receiver loans))%I.

  Lemma run_transfer api f v h x w :
    build_spec api -∗ format f Automatic [Transfer] -∗ source v [h] -∗
    owned h x -∗ runtime w None -∗
    run api (f,v) (λ out, ⌜out = Returned x⌝ ∗ format f Automatic [Transfer] ∗
       source v [h] ∗ runtime w None)%I.
  Proof.
    iIntros "#Hapi Hf Hv Hx Hw".
    iPoseProof ("Hapi" $! f v Automatic [(Transfer,(h,x))] [] w
      with "[] Hf Hv [] [Hx] Hw") as "H".
    - by iPureIntro; apply covers_self.
    - by rewrite /borrowed_list /=.
    - by rewrite /borrowed_list /= right_id.
    - iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after [-> ->]) "[(Hf & Hv & _) Hw]". by iFrame.
  Qed.

  Lemma run_retain api f v h x w :
    build_spec api -∗ format f Automatic [Retain] -∗ source v [h] -∗
    receiver h x -∗ runtime w None -∗
    run api (f,v) (λ out, ⌜out = Returned x⌝ ∗ format f Automatic [Retain] ∗
       source v [h] ∗ receiver h x ∗ runtime w None)%I.
  Proof.
    iIntros "#Hapi Hf Hv Hx Hw".
    iPoseProof ("Hapi" $! f v Automatic [(Retain,(h,x))] [(h,x)] w
      with "[] Hf Hv [Hx] [] Hw") as "H".
    - by iPureIntro; apply covers_self.
    - by rewrite /borrowed_list /= right_id.
    - by rewrite /borrowed_list /=.
    - iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after [-> ->]) "[(Hf & Hv & Hx) Hw]".
      iEval (rewrite /borrowed_list /= right_id) in "Hx". by iFrame.
  Qed.

  Variable null : H.
  Definition null_spec (api : entry) :=
    (□ ∀ f v mode w saved,
      format f Automatic [mode] -∗ source v [null] -∗ runtime w saved -∗
      run_effect runtime api (f,v) (null_input m saved) w
        (λ _ _, format f Automatic [mode] ∗ source v [null]))%I.

  Lemma propagate api f v mode w e :
    null_spec api -∗ format f Automatic [mode] -∗ source v [null] -∗ runtime w (Some e) -∗
    run api (f,v) (λ out, ⌜out = Raised e⌝ ∗ format f Automatic [mode] ∗
       source v [null] ∗ runtime w (Some e))%I.
  Proof.
    iIntros "#Hapi Hf Hv Hw". iApply (run_wand with "(Hapi Hf Hv Hw)").
    iIntros (out) "H". iDestruct "H" as (after [-> ->]) "[(Hf & Hv) Hw]". by iFrame.
  Qed.
End Contract.

Section Store.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Context {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable empty : Id.
  Variable m : build_model (sequence_world Id) Id E.
  Hypothesis Htuples : tuples m = storage_packing effects empty.

  Lemma build_group γ η w roots t loans (args : list (ownership * Id)) :
    args ≠ [] -> covers loans (inputs Retain args) ->
    sequence_heap w !! t = None -> is_class (sequence_heap w) (family_class effects TuplePayload) ->
    sequence_store γ η w roots -∗ list_roots γ loans -∗
    list_roots γ (inputs Transfer args) ==∗
    ∃ after, ⌜build m ExplicitTuple args w (Returned t) after⌝ ∗
      sequence_store γ η after ((roots ⊎ {[+ t +]}) ∖ list_to_set_disj (inputs Transfer args)) ∗
      published γ η t 1 (fresh_header effects TuplePayload) TuplePayload args.*2 ∗
      root γ t ∗ list_roots γ loans.
  Proof.
    iIntros (Hne Hcover Hfresh Hclass) "Hs Hborrow Hmove".
    have Hne' : args.*2 ≠ [] by destruct args.
    have Hloans : covers (loans ++ inputs Transfer args) args.*2.
    { intros y Hy. apply elem_of_app. destruct (inputs_complete args y Hy); [left; by apply Hcover|by right]. }
    iMod (pack_nonempty effects empty γ η w roots t _ _ Hne' Hloans Hfresh Hclass
      with "Hs [Hborrow Hmove]") as (after Hpack) "(Hs & Ht & Hr & Hargs)".
    { rewrite list_roots_app. by iFrame. }
    rewrite list_roots_app. iDestruct "Hargs" as "[$ Hmove]".
    iDestruct "Hs" as "(%Hconsistent & Hs & Hrows)".
    iMod (release_list_roots with "Hs Hmove") as "Hs".
    iModIntro. iExists after. iFrame. iSplit; last done.
    iPureIntro. simpl. by rewrite Htuples.
  Qed.
End Store.
