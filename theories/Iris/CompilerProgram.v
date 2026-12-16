From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Text CacheProgram CompilerStages
  CompilerLedger CompilerProgram.
From SnakeEyes.Iris Require Import Contract Ownership Loan ResultLoan ScalarLoan ScalarResult
  CountedTransition RegisteredReply RegisteredDrop RegisteredResult RegisteredCall
  PrivateReply Realization CompilerStages.

Section Program.
  Context {S T : Type} `{Countable Id}.
  Variable c : callbacks S Id T.
  Variable pool : object_heap Id.
  Local Notation m := (CompilerProgram.public c).
  Local Notation q := (CompilerProgram.counted c).
  Local Notation no := (λ _,None).
  Local Notation get := (λ _ : unit,reserve c).

  Record supported := {
    filename_ok : ready pool Some (decode_file c);
    arena_ok : ready pool no get;
    audit_ok : ready pool no (report c);
    parse_ok : ready pool no (parse_tree c);
    emit_ok : ready pool Some (produce c)
  }.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation plain := (compile m).
  Local Notation observed := (compile q).
  Local Notation call item f := (answer γ pool η item f).
  Local Notation dispose item f := (RegisteredDrop.entry γ pool η item f).
  Local Notation check := (λ a : opened Id,report c a.1).
  Local Notation read := (λ a : opened Id,parse_tree c a.1).
  Local Notation build := (λ a : opened Id * T,produce c (a.1.1,a.2)).

  Definition services := Entries
    (call Some (decode_file c)) (dispose Some (release c))
    (call no get) (dispose no (recycle c))
    (call no check) (call no read) (call Some build).
  Definition entry := CompilerStages.entry services.

  Lemma realize : realizable entry.
  Proof.
    apply CompilerStages.realize. repeat apply conj;
      first [apply realize_answer|apply RegisteredDrop.realize].
  Qed.

  Variable bytes : text -> iProp Σ.
  Local Notation args := (together bytes bytes).
  Local Notation active := (together (together bytes hold) (scalar (A:=unit))).

  (* In this implementation the arena and the syntax tree live in
     callback state. Only filename, result and exception have graph
     identities. The generic stage contracts allow linear private
     tickets for runtimes that expose separate arena storage. *)
  Theorem implement : supported -> ⊢ loan_operation current args hold observed entry.
  Proof.
    intros Hsafe. iApply (CompilerStages.implement q current bytes hold scalar scalar services).
    iSplit; first iApply (implement_reply γ pool η Some (decode_file c) bytes (filename_ok Hsafe)).
    iSplit; first iApply (RegisteredDrop.implement γ pool η Some (release c)).
    iSplit; first iApply (implement_reply γ pool η no get scalar (arena_ok Hsafe)).
    iSplit; first iApply (RegisteredDrop.implement γ pool η no (recycle c)).
    iSplit.
    { iApply (implement_reply γ pool η no check active). intros a s. apply (audit_ok Hsafe). }
    iSplit.
    { iApply (implement_reply γ pool η no read active). intros a s. apply (parse_ok Hsafe). }
    iApply (scalar_service current active hold (λ a,write_code q a.1) (emit services)).
    iApply (implement_reply γ pool η Some build (together active scalar)).
    intros a s. apply (emit_ok Hsafe).
  Qed.

  Local Notation account := (λ a,track_compile m q (linked c) a).

  Lemma hidden : supported ->
    ⊢ loan_operation (private_roots γ pool η) args hold plain entry.
  Proof.
    intros Hsafe. iApply (hide γ pool η args plain observed entry account).
    iApply (implement Hsafe).
  Qed.

  Theorem execute a s rs out t :
    supported -> CompilerProgram.run c a s = (out,t) ->
    args a -∗ store s rs None ==∗ args a ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iApply (RegisteredCall.execute γ pool η args plain observed entry account
      a (CompilerProgram.run c a) s rs out t realize (run_ok c a) Hrun with "[] Ha Hw").
    iApply (implement Hsafe).
  Qed.
End Program.
