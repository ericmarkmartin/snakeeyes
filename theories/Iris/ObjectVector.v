From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result VectorArguments VectorCall VariadicCalls ObjectArguments.
From SnakeEyes.Iris Require Import Contract Ownership RootList Realization BindingScope RealizeResult Methods
  VectorArguments VectorCall VectorDispatch VariadicCalls ObjectArguments CoveredRoots.

Definition positional_frame {Id} (xs : list Id) := (None : option Id, VectorArgs xs []).

Section Graph.
  Context {W Key Slot E : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable v : vector_model W Id Key Slot E.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ (heap_of v) rest).
  Local Notation receiver := (rooted_receiver γ).
  Local Notation params := (rooted_parameters γ (λ _ : list Id, (emp%I : iProp Σ))).
  Variable kind : vector_entry.

  Lemma prepare_roots :
    ⊢ prepare v runtime receiver kind positional_frame receiver params.
  Proof.
    iIntros "!>" (h f args loans w Hcover) "Hl Hw".
    have Haccess : ∀ p x : Id, receiver p x -∗ ⌜p = x⌝ ∗ root γ x.
    { iIntros (p x) "$". }
    iMod (lend_roots γ receiver eq Haccess
      (heap_of v) rest w loans ((h,f) :: args) Hcover with "Hl Hw")
      as "(%Hfacts & Hr & Hw & Hclose)".
    destruct Hfacts as [Hsame Hlive].
    apply Forall_cons in Hsame as [Hhf Hsame]. apply Forall_cons in Hlive as [_ Hlive].
    have Heq : args.*1 = args.*2 := same_positions _ Hsame.
    iDestruct "Hr" as "[Hf Hr]".
    iModIntro. iFrame "Hw". iSplit; first done. iSplitL "Hf"; first by iFrame.
    iSplitL "Hr".
    { rewrite /rooted_parameters Heq positional_roots. by iFrame. }
    iIntros (after err) "[_ Hf] (_ & Hr & _) Hw".
    iApply ("Hclose" with "[Hf Hr] Hw"). rewrite positional_roots. by iFrame.
  Qed.

  Variable worker : binding Σ (Id * option Id * vector_args Id) (api_result Id E).
  Definition objargs := scoped (pass positional_frame kind (rooted_binding γ worker)).

  Theorem from_vector arity :
    vector_spec v runtime receiver params kind (rooted_binding γ worker) -∗
    object_arguments v runtime receiver kind arity objargs.
  Proof. iIntros "Hv". by iApply (expose_vector with "[] Hv"); iApply prepare_roots. Qed.

  Theorem from_flat arity :
    (□ ∀ names, flat_vector_spec v runtime (root γ) names kind (vector_entry_at worker names)) -∗
    object_arguments v runtime receiver kind arity objargs.
  Proof. rewrite -(rooted_vector_entries γ v rest worker kind). apply from_vector. Qed.

  Theorem as_variadic m arity :
    vectors m = v ->
    vector_spec v runtime receiver params kind (rooted_binding γ worker) -∗
    objects_spec m runtime receiver kind arity objargs.
  Proof. intros Hv. rewrite -(objects_exact _ _ _ _ _ _ _ Hv). apply from_vector. Qed.

  (* A realization of the underlying vector service supplies an actual
     rooted result even when it aliases the target or an input. *)
  Theorem realize_objargs_with :
    realizable worker -> realizes_with objargs (success_refs (root γ)).
  Proof.
    intros Hworker. apply realize_scope_with. intros hs Φ.
    rewrite /pass /=. destruct (arrange kind hs) as [[h xs]|]; last by iIntros "[]".
    apply Hworker.
  Qed.

  Theorem realize_objargs : realizable worker -> realizable objargs.
  Proof. intros Hworker. exact (realize_forget _ _ (realize_objargs_with Hworker)). Qed.
End Graph.
