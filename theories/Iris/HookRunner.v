From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects Text CacheProgram
  Ledger CacheLedger HookBody HookLedger HookProgram HookRunner.
From SnakeEyes.Iris Require Import Contract Methods Ownership ScalarLoan Loan ObjectCall Publication
  RegisteredReply RegisteredResult RegisteredHook RegisteredCall PrivateReply CountedTransition
  HookBody HookPublic Realization.

Section Runner.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation m := (public c).
  Local Notation q := (HookProgram.counted c).
  Local Notation ops := (services c pool γ η).
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation stored := (CountedTransition.counted γ pool η).
  Local Notation state := (private_roots γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation ordinary := (import_name m).
  Local Notation precise := (import_name q).
  Local Notation route := (track_name m q (linked c)).

  Definition entry := HookBody.entry ops.
  Lemma implement : supported c pool -> ⊢ loan_operation current hold hold precise entry.
  Proof.
    intros Hsafe. iApply (implement_entry q current hold ops).
    iApply (supplied c pool γ η Hsafe).
  Qed.

  Lemma realize : realizable entry.
  Proof. apply realize_entry, realize_services. Qed.

  Lemma hidden : supported c pool -> ⊢ loan_operation state hold hold ordinary entry.
  Proof.
    intros Hsafe. iApply (hide γ pool η hold ordinary precise entry route).
    iApply (implement Hsafe).
  Qed.

  Theorem publish {A V K} receive (resolve : binding Σ A Id)
      (denotes : V -> option K -> Prop) owns (give : binding Σ (api_result Id Id) V) :
    supported c pool ->
    loan_spec state receive hold resolve -∗
    publication_spec state hold denotes owns give -∗
    unary_spec state receive ordinary
      (owned_binding denotes owns (loan_binding resolve (publish_binding entry give))).
  Proof.
    iIntros (Hsafe) "Hresolve Hgive".
    iApply (RegisteredCall.publish γ pool η hold ordinary precise entry route
      receive resolve denotes owns give with "[] Hresolve Hgive").
    iApply (implement Hsafe).
  Qed.

  Theorem execute key s rs out next :
    supported c pool -> run_import c key s = (out,next) ->
    hold key -∗ stored s rs None ==∗ hold key ∗ result rs out next.
  Proof.
    iIntros (Hsafe Hnext) "Hkey Hw".
    iApply (RegisteredCall.execute γ pool η hold ordinary precise entry route
      key (run_import c key) s rs out next realize (import_ok c key) Hnext
      with "[] Hkey Hw"). iApply (implement Hsafe).
  Qed.

  Corollary execute_closed key s rs out next :
    supported c pool -> run_import c key s = (out,next) ->
    hold key -∗ stored s rs None ==∗ hold key ∗
      stored (close (cache_ops c) out next) rs (pending out).
  Proof.
    iIntros (Hsafe Hnext) "Hkey Hw".
    iMod (execute _ _ _ _ _ Hsafe Hnext with "Hkey Hw") as "[$ H]".
    iApply (release_root (cache_ops c) γ pool η rs out next with "H").
  Qed.

  Variable decode : text -> EffectProgram.program S Id Id.
  Local Notation plain_decode := (λ a,related (decode a)).
  Local Notation recorded := (observe Some decode (λ _,None)).
  Local Notation raw := (import_bytes m plain_decode).
  Local Notation detailed := (import_bytes q recorded).
  Local Notation account := (λ a,track_bytes m q (linked c) plain_decode recorded a
    (track_answer Some decode a)).
  Definition bytes := bytes_entry ops (answer γ pool η Some decode).

  Lemma implement_bytes :
    supported c pool -> ready pool Some decode ->
    ⊢ loan_operation current scalar hold detailed bytes.
  Proof.
    intros Hsafe Hd. iApply (HookPublic.implement_bytes q current hold ops
      (answer γ pool η Some decode) recorded).
    - iApply (supplied c pool γ η Hsafe).
    - iApply (implement_reply γ pool η Some decode scalar Hd).
  Qed.

  Lemma realize_bytes : realizable bytes.
  Proof. apply HookPublic.realize_bytes; [apply realize_services|apply realize_answer]. Qed.

  Lemma hidden_bytes : supported c pool -> ready pool Some decode ->
    ⊢ loan_operation state scalar hold raw bytes.
  Proof.
    intros Hsafe Hd. iApply (hide γ pool η scalar raw detailed bytes account).
    iApply (implement_bytes Hsafe Hd).
  Qed.

  Theorem execute_bytes input s rs out next :
    supported c pool -> ready pool Some decode -> run_bytes c decode input s = (out,next) ->
    stored s rs None ==∗ result rs out next.
  Proof.
    iIntros (Hsafe Hd Hnext) "Hw".
    iMod (RegisteredCall.execute γ pool η scalar raw detailed bytes account
      input (run_bytes c decode input) s rs out next realize_bytes (bytes_ok c decode input)
      Hnext with "[] [] Hw") as "[_ H]"; [iApply (implement_bytes Hsafe Hd)|done|by iFrame].
  Qed.
End Runner.
