From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Modules ImportCache
  AddThenGet CacheProgram CacheProfile CacheBuilder Accounted CachePair.
From SnakeEyes.Iris Require Import Contract Methods OperatorPhase Ownership Loan ScalarLoan
  ResultLoan NextLoan RegisteredReply RegisteredStorage CountedTransition CacheInsert
  CacheAssembly RegisteredCache BuilderBytes BuilderExecute Realization.

Section Combined.
  Context `{Countable Id} {S : Type}.
  Variable b : builder S Id.
  Variable d : Id.
  Variable pool : object_heap Id.
  Local Notation p := (callbacks b).
  Local Notation add := (insertion b).
  Local Notation read := (profile p).
  Local Notation result := (api_result (option Id) Id).

  Definition supported :=
    BuilderBytes.supported b d pool ∧ RegisteredCache.supported p pool.

  Lemma accounted_pair input key :
    supported -> accounted None id (add_then_get add read input key) (run_both b input key).
  Proof.
    intros [[(_ & _ & _ & Hinit & _) [_ Hdecode]] _].
    exact (both_ok b input key Hinit Hdecode).
  Qed.

  Definition close (out : result) s :=
    match out with Returned (Some x) => dispose p x None s | _ => s end.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation inner := (registered γ pool η).
  Local Notation outer := (pinned inner hold d).
  Local Notation make := (BuilderBytes.entry b d pool γ η).
  Local Notation use := (CacheAssembly.lookup read (opened p γ pool η)
    (RegisteredCache.services p pool γ η)).
  Local Notation release := (drop p γ pool η).

  Definition entry := next_entry make use release.

  (* The same registered state, table pin and drop operation serve
     both calls. The newly added module is not an input to lookup. *)
  Theorem implement_pair :
    supported -> ⊢ loan_operation outer (together scalar hold) (accepted_ref hold)
      (λ a, add_then_get add read a.1 a.2) entry.
  Proof.
    intros [Ha Hg].
    iApply (implement_next outer scalar hold hold (accepted_ref hold) make use release
      (add_bytes add true) (get_module read) (release_value (module_ops add))).
    - iApply (implement_bytes b d pool γ η Ha).
    - iApply (with_pin inner hold d). iApply (implement_lookup p pool γ η Hg).
    - iApply (BuilderBytes.release_ok b d pool γ η).
  Qed.

  Lemma realize_pair : realizable entry.
  Proof.
    apply realize_next.
    - apply realize_bytes.
    - apply realize_lookup. apply realize_services.
    - apply realize_counted.
  Qed.

  Definition delivered rs (out : result) s :=
    (hold d ∗ success_refs (accepted_ref hold) out ∗
     counted γ pool η s (register rs (issued id out)) (pending out))%I.

  Theorem execute input key s rs out next :
    supported -> run_both b input key s = (out,next) ->
    hold key -∗ outer (s,rs) None ==∗ hold key ∗ delivered rs out next.
  Proof.
    iIntros (Hok Hexec) "Hk Hw".
    iPoseProof (implement_pair Hok $! (input,key) (s,rs) with "[Hk] Hw") as "H".
    { by iFrame. }
    iMod (realize_pair (input,key) _ with "H") as (r) "H".
    iDestruct "H" as (after Hrun) "[[[_ Hk] Hout] [Hd Hw]]".
    apply (accounted_pair input key Hok s rs) in Hrun.
    rewrite Hexec in Hrun. destruct Hrun as [-> ->]. by iFrame.
  Qed.

  Lemma release_result rs out next :
    delivered rs out next ==∗ outer (close out next,rs) (pending out).
  Proof.
    iIntros "H". destruct out as [[x|]|e].
    - iApply (release_delivered b d pool γ η rs (Returned x) next with "H").
    - iDestruct "H" as "[Hd [_ Hw]]". by iFrame.
    - iDestruct "H" as "[Hd [_ Hw]]". by iFrame.
  Qed.

  Corollary closed input key s rs out next :
    supported -> run_both b input key s = (out,next) ->
    hold key -∗ outer (s,rs) None ==∗ hold key ∗ outer (close out next,rs) (pending out).
  Proof.
    iIntros (Hok Hexec) "Hk Hw".
    iMod (execute _ _ _ _ _ _ Hok Hexec with "Hk Hw") as "[$ H]".
    iApply (release_result with "H").
  Qed.
End Combined.
