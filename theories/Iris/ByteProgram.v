From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Objects CacheProgram CacheBuilder
  Codecs NamespaceProgram ExecProgram PathProgram ByteExecution ByteLedger ByteProgram.
From SnakeEyes.Iris Require Import Contract Loan LoanFrame Ownership CountedTransition
  RegisteredReply RegisteredResult RegisteredCall RegisteredBuilder RegisteredStorage
  PrivateReply Realization NamespaceProgram ExecProgram PathProgram ByteExecution.

Section Execution.
  Context {S : Type} `{Countable Id}.
  Variable c : PathProgram.callbacks S Id.
  Variable table : Id.
  Variable pool : object_heap Id.
  Local Notation obj := (PathProgram.objects c).
  Local Notation init := (setup obj).
  Local Notation b := (NamespaceProgram.cache init).
  Local Notation p := (CacheBuilder.callbacks b).
  Local Notation m := (ByteProgram.public c).
  Local Notation q := (ByteProgram.counted c).

  Record supported := {
    objects_ok : ExecProgram.supported obj table pool;
    names_ready : RegisteredReply.ready pool Some (translate b);
    names_valid : decodes b;
    files_ready : RegisteredReply.ready pool Some (decode_file c);
    guess_ready : RegisteredReply.ready pool Some (derive c)
  }.

  Lemma paths_ok : supported -> PathProgram.supported c pool.
  Proof.
    intros Hs. split; first apply (files_ready Hs).
    split; [exact (resolves _ _ _ (objects_ok Hs))|apply (guess_ready Hs)].
  Qed.

  Lemma link_ok : supported -> links m q.
  Proof.
    intros Hs. apply ByteProgram.linked; last apply (names_valid Hs).
    exact (ExecProgram.initialized _ _ _ (objects_ok Hs)).
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation pin := (hold table).
  Local Notation outer := (reserved pin current).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation state := (private_roots γ pool η).
  Local Notation plain := (ByteExecution.execute m).
  Local Notation observed := (ByteExecution.execute q).
  Local Notation result := (returned γ pool η).
  Local Notation read := (answer γ pool η Some (translate b)).

  Definition services := Entries read (PathProgram.services c pool γ η)
    (ExecProgram.entry obj table pool γ η).
  Definition entry := ByteExecution.entry services.

  Lemma realize : realizable entry.
  Proof.
    apply ByteExecution.realize. split; first apply realize_answer.
    split; [apply PathProgram.realize|apply ExecProgram.realize].
  Qed.

  Variable bytes : text -> iProp Σ.
  Local Notation caller := (input bytes hold).
  Local Notation args := (kept pin caller).

  (* Byte strings need not be persistent. The table's pinned root
     survives decoding and inference even when either runs Python. *)
  Theorem implement_pinned :
    supported -> ⊢ loan_operation outer caller hold observed entry.
  Proof.
    intros Hsafe. iApply (ByteExecution.implement q outer bytes hold services).
    iSplit.
    - iApply (reserve_loan pin current bytes hold (decode_name q) read).
      iApply (certify pool γ η bytes Some (translate b)
        (decode_call (CacheBuilder.codec b) UTF8 None) (names_ready Hsafe)).
      intros raw w out t. apply (decode_exact _ _ _ _ _ (names_valid Hsafe)).
    - iSplit.
      + iApply (PathProgram.implement c pool γ η bytes pin (paths_ok Hsafe)).
      + iApply (ExecProgram.implement_pinned obj table pool γ η (objects_ok Hsafe)).
  Qed.

  Theorem implement : supported -> ⊢ loan_operation current args hold observed entry.
  Proof. intros Hsafe. rewrite loan_frame. exact (implement_pinned Hsafe). Qed.

  Local Notation account Hsafe := (λ a,track_execute m q (link_ok Hsafe) a).

  Lemma hidden : supported -> ⊢ loan_operation state args hold plain entry.
  Proof.
    intros Hsafe. iApply (hide γ pool η args plain observed entry (account Hsafe)).
    iApply (implement Hsafe).
  Qed.

  Theorem execute a s rs out t :
    supported -> ByteProgram.run c a s = (out,t) ->
    args a -∗ store s rs None ==∗ args a ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw". have Hs := objects_ok Hsafe.
    iApply (RegisteredCall.execute γ pool η args plain observed entry (account Hsafe)
      a (ByteProgram.run c a) s rs out t realize
      (run_ok c a (ExecProgram.initialized obj table pool Hs)
        (NamespaceProgram.survives init table pool (prepared _ _ _ Hs))) Hrun with "[] Ha Hw").
    iApply (implement Hsafe).
  Qed.

  Corollary close_result a s rs out t :
    supported -> ByteProgram.run c a s = (out,t) ->
    args a -∗ store s rs None ==∗ args a ∗ store (close p out t) rs (pending out).
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iMod (execute a s rs out t Hsafe Hrun with "Ha Hw") as "[$ H]".
    iApply (release_root p γ pool η rs out t with "H").
  Qed.
End Execution.
