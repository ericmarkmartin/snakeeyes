From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects SequenceStorage BuilderProfile
  BuildValue BuildFormat ObjectBuild.
From SnakeEyes.Iris Require Import Contract Effects ArgumentList Ownership RootList Methods
  Loan Publication RealizePublication GraphHandles BuildValue PackExecution ObjectInput
  ObjectReserve BuildTags.

Section Identifiers.
  Context {Id : Type}.
  Implicit Types (args : list (ownership * Id)).

  Definition logical_args args := tagged_map (λ x, (x,x)) args.

  Lemma logical_modes args : (logical_args args).*1 = args.*1.
  Proof.
    induction args as [|[mode x] tail IH]; first done. exact (f_equal (cons mode) IH).
  Qed.

  Lemma logical_inputs args mode :
    inputs mode (logical_args args) = identities (inputs mode args).
  Proof.
    induction args as [|[[] x] tail IH]; first done;
      destruct mode; first [exact IH|exact (f_equal (cons (x,x)) IH)].
  Qed.

  Lemma logical_tagged args : tagged_map snd (logical_args args) = args.
  Proof.
    induction args as [|[mode x] tail IH]; first done. exact (f_equal (cons (mode,x)) IH).
  Qed.
End Identifiers.

Section Execution.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Local Notation runtime := (state policy γ η ρ empty none system).
  Local Notation profile := (model policy empty none system).
  Local Notation handle := (graph_handle γ).
  Local Notation answer := (prediction policy empty none).
  Local Notation roots := (list_roots γ).

  (* Execute the decoder and the actual graph transformations. The
     postcondition restores all loans and publishes one result root on
     success. No transferred root is returned separately. *)
  Theorem object_execution s how args loans w :
    accepts how args.*1 s -> covers loans (inputs Retain args) ->
    let r := answer how args w in
    roots loans -∗ roots (inputs Transfer args) -∗ runtime w None ==∗
      ⌜BuildValue.build profile how args w r.1 r.2⌝ ∗
      roots loans ∗ runtime r.2 (pending r.1) ∗ success_refs (root γ) r.1.
  Proof.
    iIntros (Hs Hcover r) "Hl Hm Hw".
    iPoseProof (run_objects policy γ η ρ empty none system handle handle identity_binding
      publish_logical (@eq (option Id)) handle s how (logical_args args) (identities loans) w
      with "[] [] [] [Hl] [Hm] Hw") as "H".
    - by rewrite logical_modes.
    - rewrite logical_inputs. by apply identities_covered.
    - iIntros "!>" (p x) "$". iIntros "[_ $]".
    - iApply logical_loan.
    - iApply logical_publication.
    - by rewrite identity_roots.
    - by rewrite logical_inputs identity_roots.
    - iMod (realize_entry policy γ η ρ empty none identity_binding publish_logical
        (@eq (option Id)) handle realize_identity realize_logical _ _ with "H") as (out) "[Hv H]".
      iDestruct "H" as (after [Hstep [-> ->]]) "[Hl Hw]".
      rewrite logical_tagged in Hstep.
      iEval (rewrite logical_tagged) in "Hv". iEval (rewrite logical_tagged) in "Hw".
      iDestruct "Hv" as (v) "Hv".
      iDestruct (reference_exact with "Hv") as "[_ Href]".
      iModIntro. iSplit; first done. rewrite -identity_roots. iFrame "Hl Hw".
      unfold r. by destruct (answer how args w).1.
  Qed.
End Execution.
