From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text Compilation ImportExecution
  NamespaceProgram ExecProgram CompilerStages CompilerProgram PathProgram ModulePublish
  PublishProgram PublishAgreement.
From SnakeEyes.Iris Require Import Contract Loan Ownership ObjectCall Publication UnaryRefinement
  CountedTransition RegisteredResult Realization RegisteredHandle NamespaceProgram ExecProgram
  ByteProgram PresentHandle PublishProgram PublishServices.
Require SnakeEyes.Iris.ExecExport.

Section Export.
  Context {S T : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : CompilerProgram.callbacks S Id T.
  Variable e : PathProgram.callbacks S Id.
  Variable table : Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation init := (setup (PathProgram.objects e)).
  Local Notation runtime := (ExecExport.runtime table pool γ η).
  Local Notation hold := (root γ).
  Local Notation pin := (hold table).
  Local Notation current := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation bytes := (PresentHandle.matches (Σ:=Σ) (A:=text)).
  Local Notation args := (pair_resources bytes bytes).
  Local Notation plain := (ModulePublish.publish (PublishProgram.public c e)).
  Local Notation observed := (ModulePublish.publish (PublishProgram.counted c e)).
  Local Notation client := (PublishServices.entry c e table pool γ η).
  Local Notation holds H := (objects_ok _ _ _ (proj2 H)).
  Local Notation links H := (λ a,PublishProgram.linked c e a
    (initialized _ _ _ (holds H)) (names_valid _ _ _ (proj2 H))).

  Definition logical := owned_binding (E:=Id) (@eq (option Id)) (logical_handle hold) client.

  Theorem logical_ok :
    supported c e table pool -> ⊢ unary_spec runtime args plain logical.
  Proof.
    intros Hsafe. iApply (RegisteredHandle.hide γ pool η pin args plain observed (links Hsafe)).
    iApply (PublishServices.implement c e table pool γ η Hsafe).
  Qed.

  Theorem public {A P} (m : execution_model S A Id P Id) (cm : compiler S A Id Id T) :
    stages c e m cm -> supported c e table pool ->
    ⊢ unary_spec runtime args (λ a,ImportExecution.publish m cm a.1 a.2) logical.
  Proof.
    intros Hfit Hsafe. iApply (unary_refines runtime args plain); last by iApply logical_ok.
    intros [source name] s out t Hstep. apply publish_exact.
    exact (ModulePublish.refine _ _ _ (PublishAgreement.compatible c e m cm Hfit) s out t Hstep).
  Qed.

  Lemma realize : realizable logical.
  Proof. apply realize_owned,PublishServices.realize. Qed.

  (* The raw client never passes an error sentinel to the importer.
     Its result determines exactly which extra occurrence is owned. *)
  Theorem run_exact a s rs out t :
    supported c e table pool -> PublishProgram.run c e a s = (out,t) ->
    pin -∗ current s rs None -∗
    Contract.run client (Some a.1,Some a.2) (λ v,⌜v = (encode_result Some None out).1⌝ ∗
      pin ∗ result rs out t)%I.
  Proof.
    iIntros (Hsafe Hrun) "Hpin Hw".
    have Hs := holds Hsafe.
    have Hcode : EffectProgram.implements (plain a) (PublishProgram.run c e a).
    { exact (PublishProgram.run_ok c e a (initialized _ _ _ Hs)
        (NamespaceProgram.survives init table pool (prepared _ _ _ Hs))). }
    iPoseProof (RegisteredHandle.run_exact γ pool η pin args plain observed (links Hsafe)
      client (Some a.1,Some a.2) a (PublishProgram.run c e a) s rs out t Hcode Hrun
      with "[] [] Hpin Hw") as "H".
    - iApply (PublishServices.implement c e table pool γ η Hsafe).
    - done.
    - iApply (run_wand client with "H"). by iIntros (v) "($ & _ & $)".
  Qed.

  Corollary execute a s rs out t :
    supported c e table pool -> PublishProgram.run c e a s = (out,t) ->
    pin -∗ current s rs None ==∗ pin ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Hpin Hw".
    iPoseProof (run_exact a s rs out t Hsafe Hrun with "Hpin Hw") as "H".
    iMod (PublishServices.realize c e table pool γ η _ _ with "H") as (v) "[_ $]". done.
  Qed.
End Export.
