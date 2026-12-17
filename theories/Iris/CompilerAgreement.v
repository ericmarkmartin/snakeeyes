From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text Compilation CompilerModes
  CompilerAgreement.
From SnakeEyes.Iris Require Import Contract Loan Publication PairExport Ownership PrivateReply
  ScalarLoan Realization Compilation CompilerProgram CompileExport CompilerModes.

Section Services.
  Context {S T M : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : CompilerModes.callbacks S Id T.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable mode : M -> option start -> Prop.
  Variable decode : M -> option start.
  Local Notation selected k := (CompilerModes.select c k).
  Local Notation runtime := (private_roots γ pool η).
  Local Notation hold := (root γ).
  Local Notation f := (CompilerModes.public c).
  Local Notation kind_ok := (∀ flag kind,mode flag kind -> decode flag = kind).

  Definition supported := ∀ kind,CompilerProgram.supported (selected kind) pool.

  Section Handles.
    Context {Str K V : Type}.
    Variable bytes : Str -> text -> iProp Σ.
    Variable payload : text -> iProp Σ.
    Variable denotes : V -> option K -> Prop.
    Variable owns : K -> Id -> iProp Σ.
    Variable read : binding Σ Str text.
    Variable give : binding Σ (api_result Id Id) V.

    Definition service kind := PairExport.service (CompilerProgram.entry (selected kind) pool γ η)
      denotes owns read read give.
    Definition entry := choose decode service.

    Theorem implement :
      supported -> kind_ok ->
      loan_spec runtime bytes payload read -∗ publication_spec runtime hold denotes owns give -∗
      spec f runtime bytes mode entry.
    Proof.
      iIntros (Hs Hdec) "#Hread #Hgive".
      iApply (from_services f runtime bytes mode decode service Hdec). iIntros "!>" (k).
      by iApply (CompileExport.implement (selected k) pool γ η bytes payload denotes owns read give
        (Hs k) with "Hread Hgive").
    Qed.

    Theorem public {A} (m : compiler S A Id Id T) :
      stages c m -> supported -> kind_ok ->
      loan_spec runtime bytes payload read -∗ publication_spec runtime hold denotes owns give -∗
      compile_spec m runtime bytes mode entry.
    Proof.
      iIntros (Hfit Hs Hdec) "Hread Hgive".
      rewrite projection.
      iApply (refine f runtime bytes mode _ entry
        (λ k a,CompilerAgreement.specialize c m k a Hfit)).
      by iApply (implement Hs Hdec with "Hread Hgive").
    Qed.

    Lemma realize : realizable read -> realizable give -> realizable entry.
    Proof.
      intros Hr Hg. apply CompilerModes.realize. intros k.
      exact (CompileExport.realize (selected k) pool γ η denotes owns read give Hr Hg).
    Qed.
  End Handles.

  Definition logical := choose decode (λ k,CompileExport.logical (selected k) pool γ η).
  Local Notation chars := (logical_handle (scalar (Σ:=Σ) (A:=text))).

  Theorem logical_ok :
    supported -> kind_ok -> ⊢ spec f runtime chars mode logical.
  Proof.
    intros Hs Hdec. apply CompilerModes.implement; first done.
    intros k. exact (CompileExport.logical_ok (selected k) pool γ η (Hs k)).
  Qed.

  Lemma realize_logical : realizable logical.
  Proof. apply CompilerModes.realize. intros k. exact (CompileExport.realize_logical (selected k) pool γ η). Qed.
End Services.
