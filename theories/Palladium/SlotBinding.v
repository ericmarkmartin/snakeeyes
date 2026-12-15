From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Length Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences
  Length SlotProgram ResolveLabels CallbackRefinement.

Section Dispatch.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Local Notation model := (sequence_model limit fault).
  Local Notation world := (sequence_state Id).
  Local Notation result := (api_result (length_value limit) Id).
  Local Notation method := (invoke_body limit fault).

  Definition named_slots := runtime_layer model (invoke_callback model) method.

  (* Equality is needed for the selected slot only. The missing-slot
     branch does not enter any body. *)
  Theorem body_dispatch x w out after :
    size_action named_slots x w out after <-> size_action model x w out after.
  Proof.
    split; intros [e final Hnone Herror|k r final Hk Hcall].
    - by eapply Missing.
    - eapply Dispatch; [exact Hk|]. by apply (invoke_body_exact limit fault k x w r final Hk).
    - by eapply Missing.
    - eapply Dispatch; [exact Hk|]. by apply (invoke_body_exact limit fault k x w r final Hk).
  Qed.

  Lemma slot_refinement :
    implements_action (size_action model) (size_action named_slots).
  Proof.
    intros x w (out & after & Hcall). split.
    - exists out, after. by apply body_dispatch.
    - intros r final. by apply body_dispatch.
  Qed.

  Section Generic.
    Context {Handle : Type} {Σ : gFunctors}.
    Variable runtime : world -> option Id -> iProp Σ.
    Variable receiver : Handle -> Id -> iProp Σ.
    Variable entry : binding Σ Handle result.
    Local Notation spec op := (generic_size_spec limit (lookup_length model)
      (missing_length model) op runtime receiver entry).

    (* The equivalence applies to logical and foreign bindings. It
       makes no assumptions about the representation of an Id. *)
    Theorem body_contract_equiv :
      spec method ⊣⊢ spec (invoke_length model).
    Proof.
      iSplit; iIntros "#Hsize !>" (p x w) "Hp Hw";
        iApply (run_unary with "Hsize Hp Hw"); iIntros (r final Hcall) "Hp Hw";
        iExists final; iFrame; iPureIntro; by apply body_dispatch.
    Qed.
  End Generic.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state world Id)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation state := (graph_runtime objects γ id aux).

  Theorem named_slot_contract :
    ⊢ generic_size_spec limit (lookup_length model) (missing_length model) method
      (physical δ state) (logical_handle (root γ)) (length_entry named_slots δ).
  Proof.
    rewrite body_contract_equiv. iIntros "!>" (p x w) "Hp Hw".
    iApply (binding_refines δ _ _ _ _ slot_refinement).
    iPoseProof (length_contract limit fault γ η δ) as "#Hsize".
    by iApply ("Hsize" with "Hp Hw").
  Qed.

  Theorem typed_named_slots Γ zs body Q :
    typed_regs model γ δ objects aux Γ zs body Q ->
    typed_regs named_slots γ δ objects aux Γ zs body Q.
  Proof.
    intros Htyped. apply (typed_entries model id (invoke_callback model)).
    - intros f. apply implements_refl.
    - apply slot_refinement.
    - by rewrite resolve_identity.
  Qed.
End Dispatch.
