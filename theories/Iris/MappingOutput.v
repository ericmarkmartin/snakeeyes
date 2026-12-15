From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Collections ListConversion MappingOutput.
From SnakeEyes.Iris Require Import Contract Argument Effects ObjectCall Methods RootedOperation
  Publication IteratorAcquisition ListConversion RootedTest Realization RealizeEffects
  RealizeOwned WithIterator DependentEffect.

Section Method.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : list_conversion W O E.
  Variable methods : mapping_methods W O E.
  Variable plain_list : W -> O -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable what : projection.
  Local Notation result := (api_result O E).
  Local Notation call := (call_method methods what).
  Local Notation explain := (explain_method methods what).
  Local Notation action := (invoke p methods plain_list what).
  Local Notation refs := (success_refs hold).

  Variable impl : conversion_entries Σ O E.
  Variable invoke_method : binding Σ O result.
  Variable inspect : binding Σ O bool.
  Variable replace : O -> binding Σ (O * E) E.

  Definition operations : iProp Σ :=
    rooted_operation runtime hold call invoke_method ∗
    rooted_test runtime hold plain_list inspect ∗
    services p runtime hold impl ∗
    □ ∀ x, explanation_spec runtime hold (is_type_error p) (explain x) (hold x) (replace x).

  Definition implemented := realizable invoke_method /\ realizable inspect /\
    ListConversion.implemented impl /\ (forall x, realizable (replace x)).

  Definition process x :=
    branch inspect (pure_binding id) (ListConversion.entry impl (replace x) ConsumeInput).
  Definition entry := dependent_binding (λ x, chain_binding invoke_method (process x)).

  (* The owned raw value becomes the result on the identity branch.
     On the other branch the diagnostic may inspect both receiver and
     raw value, and releases consume only their own independent roots. *)
  Lemma run_process x raw w :
    operations -∗ hold x -∗ hold raw -∗ runtime w None -∗
    run_effect runtime (process x) raw (output_as_list p methods plain_list what x raw) w
      (λ out _, hold x ∗ refs out).
  Proof.
    iIntros "(_ & #Htest & #Hservice & #Hreplace) Hx Hraw Hw".
    iApply (run_branch runtime hold plain_list inspect _ _ raw w _ with "Htest Hraw Hw").
    iIntros "Hraw Hw". rewrite /output_as_list. destruct (plain_list w raw) eqn:Hplain.
    - iExists w. by iFrame.
    - iPoseProof (run_conversion p runtime hold impl (explain x) (hold x) (replace x)
        ConsumeInput raw w with "Hservice Hreplace Hx Hraw Hw") as "H".
      iApply (run_effect_wand with "H"). iIntros (out after _) "(Hx & _ & Hr)". by iFrame.
  Qed.

  Lemma implementation : operations -∗ rooted_operation runtime hold action entry.
  Proof.
    iIntros "#Hoperations !>" (x w) "Hx Hw". iPoseProof "Hoperations" as "[#Hcall _]".
    iPoseProof ("Hcall" $! x w with "Hx Hw") as "H".
    rewrite /entry dependent_effect /invoke.
    iApply (run_chain runtime invoke_method (process x) x (call x)
      (output_as_list p methods plain_list what x) w _ _ with "H []").
    - by iIntros (e mid _) "$".
    - iIntros (raw mid _) "[Hx Hraw] Hw".
      by iApply (run_process x raw mid with "Hoperations Hx Hraw Hw").
  Qed.

  Definition raw_entry := publish_binding entry publish_logical.
  Definition published :=
    owned_binding (E:=E) (@eq (option O)) (logical_handle hold) raw_entry.

  Lemma publish :
    operations -∗ unary_spec runtime (logical_handle hold) action published.
  Proof.
    iIntros "#Hops". iApply (publish_rooted runtime hold (@eq (option O)) (logical_handle hold)
      publish_logical action entry with "[] []").
    - iApply logical_publication.
    - by iApply (implementation with "Hops").
  Qed.

  Lemma realize : implemented -> realizable entry.
  Proof.
    intros [Hcall [Hinspect [Hservice Hreplace]]]. unfold entry. apply realize_dependent.
    intros x. apply realize_chain; first done. unfold process. apply realize_branch.
    - exact Hinspect.
    - apply realize_pure.
    - exact (ListConversion.realize impl _ _ Hservice (Hreplace x)).
  Qed.

  Lemma realize_raw : implemented -> realizable raw_entry.
  Proof.
    intros Himpl. apply realize_publication; first exact (realize Himpl).
    iIntros ([y|e] Φ) "H"; [by iExists (Some y)|by iExists None].
  Qed.

  Lemma realize_published : implemented -> realizable published.
  Proof. intros Himpl. apply realize_owned. exact (realize_raw Himpl). Qed.
End Method.
