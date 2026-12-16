From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text Compilation CompilerStages CompilerProgram.
From SnakeEyes.Iris Require Import Contract ObjectCall Loan UnaryRefinement Publication
  ScalarLoan PairExport Ownership PrivateReply Realization CompileAt CompilerProgram.

Section Export.
  Context {S T : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S Id T.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation runtime := (private_roots γ pool η).
  Local Notation hold := (root γ).
  Local Notation runner := (CompilerProgram.entry c pool γ η).
  Local Notation p := (CompilerProgram.public c).
  Local Notation step := (CompilerStages.compile p).

  Section Handles.
    Context {Str K V : Type}.
    Variable bytes : Str -> text -> iProp Σ.
    Variable payload : text -> iProp Σ.
    Variable denotes : V -> option K -> Prop.
    Variable owns : K -> Id -> iProp Σ.
    Variable read : binding Σ Str text.
    Variable give : binding Σ (api_result Id Id) V.
    Local Notation args := (pair_resources bytes bytes).
    Local Notation service := (PairExport.service runner denotes owns read read give).

    Theorem implement :
      supported c pool ->
      loan_spec runtime bytes payload read -∗
      publication_spec runtime hold denotes owns give -∗
      unary_spec runtime args step service.
    Proof.
      iIntros (Hs) "#Hread Hgive".
      iApply (PairExport.implement runtime hold step runner bytes bytes payload payload
        denotes owns read read give with "Hread Hread Hgive []").
      iApply (CompilerProgram.hidden c pool γ η payload Hs).
    Qed.

    (* One implementation may be specific to a single start mode.
       Connecting it to the API also requires the final code fields. *)
    Theorem public {A} (m : compiler S A Id Id T) kind :
      compatible p (project m kind) -> fields p (certificate m) -> supported c pool ->
      loan_spec runtime bytes payload read -∗
      publication_spec runtime hold denotes owns give -∗
      unary_spec runtime args (CompileAt.action m (Some kind)) service.
    Proof.
      iIntros (Hfit Hfields Hs) "Hread Hgive".
      iApply (unary_refines runtime args step (CompileAt.action m (Some kind)) _
        (λ a,CompilerStages.specialize m kind p a Hfit Hfields)).
      by iApply (implement Hs with "Hread Hgive").
    Qed.

    Lemma realize : realizable read -> realizable give -> realizable service.
    Proof. intros Hr Hg. apply PairExport.realize; [done|done|done|apply CompilerProgram.realize]. Qed.
  End Handles.

  Definition logical := PairExport.logical hold runner.

  Theorem logical_ok : supported c pool -> ⊢ unary_spec runtime PairExport.inputs step logical.
  Proof.
    intros Hs. iApply (PairExport.logical_ok runtime hold step runner).
    iApply (CompilerProgram.hidden c pool γ η scalar Hs).
  Qed.

  Lemma realize_logical : realizable logical.
  Proof. apply PairExport.realize_logical,CompilerProgram.realize. Qed.
End Export.
