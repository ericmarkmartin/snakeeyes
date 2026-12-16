From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Evaluation VectorArguments.
From SnakeEyes.Iris Require Import Contract Effects Ownership RootList Size Interop.
From SnakeEyes.Palladium Require Import ParameterPlan ParameterCall ParameterOwnership
  KeywordPack KeywordDynamic KeywordLoans KeywordNative.

Definition defaults_live {W Id} `{Countable Id} (heap : W -> object_heap Id)
    (signature : W -> Id -> option (parameter_layout * list Id)) :=
  ∀ w f layout ds, signature w f = Some (layout,ds) -> Forall (live (heap w)) ds.

Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).
  Local Notation refs := (positional_refs hold).

  Lemma packed_loans q :
    refs (pack_arguments (packet_function q) (arguments (packet_args q))) ∗
      default_refs hold q ⊣⊢ packet_loans hold q.
  Proof.
    rewrite supplied_packet /pack_arguments /supplied_refs /positional_refs big_sepL_cons.
    by rewrite assoc.
  Qed.

  Lemma return_defaults q u err :
    default_refs hold q -∗ runtime u err ==∗ runtime u err.
  Proof.
    iIntros "Hd [Hg Hextra]". iDestruct "Hg" as (rs) "[Hs He]".
    iMod (release_list_roots with "Hs Hd") as "Hs". iModIntro.
    iFrame "Hextra". iExists _. by iFrame.
  Qed.

  Lemma loan_defaults w f args q :
    defaults_live heap signature ->
    selected_packet tm signature w f args = Some q ->
    runtime w None ==∗ runtime w None ∗ default_refs hold q.
  Proof.
    intros Hlive Hq. apply selected_exact in Hq as [[Hsig _] _].
    iIntros "[Hg Hextra]". iDestruct "Hg" as (rs) "[Hs He]".
    iMod (acquire_list_roots γ _ _ _ (Hlive _ _ _ _ Hsig) with "Hs") as "[Hs Hd]".
    iModIntro. iFrame "Hd Hextra". iExists _. by iFrame.
  Qed.

  (* Keep the key objects and any unused defaults private across
     suspension. Return the original vector even on a changed world,
     without using a possibly stale declaration to reconstruct it. *)
  Lemma loan_keyword_request w shape raw f xs :
    defaults_live heap signature ->
    keyword_request tm signature w shape raw = Some (f,xs) ->
    refs raw -∗ runtime w None ==∗ hold f ∗ refs xs ∗ runtime w None ∗
      (∀ u err, hold f -∗ refs xs -∗ runtime u err ==∗ refs raw ∗ runtime u err).
  Proof.
    iIntros (Hlive Hreq) "Hraw Hw".
    apply requests_exact in Hreq as (args & q & rest & _ & -> & Hq & Hplan).
    iMod (loan_defaults _ _ _ _ Hlive Hq with "Hw") as "[Hw Hd]".
    apply selected_exact in Hq as [_ [<- <-]].
    iCombine "Hraw Hd" as "Hrefs".
    iEval (rewrite packed_loans (plan_loans _ _ _ _ Hplan)) in "Hrefs".
    iDestruct "Hrefs" as "(Hf & Hkeys & Hxs & Hrest)".
    iModIntro. iFrame "Hf Hxs Hw". iIntros (u err) "Hf Hxs Hu".
    iAssert (packet_loans hold q) with "[Hf Hkeys Hxs Hrest]" as "Hrefs".
    { rewrite (plan_loans _ _ _ _ Hplan). by iFrame. }
    iEval (rewrite -packed_loans) in "Hrefs". iDestruct "Hrefs" as "[$ Hd]".
    by iApply (return_defaults with "Hd Hu").
  Qed.
End Graph.
