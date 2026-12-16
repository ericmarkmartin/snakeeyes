From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage
  BuilderProfile Packing BuildValue ObjectBuild.
From SnakeEyes.Iris Require Import Contract Ownership RootList ArgumentList
  Realization GroupState GroupBuilder GroupLifetime.

Section Entry.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.
  Local Notation state := (precise policy γ η ρ empty none system typ).
  Local Notation roots := (list_roots γ).
  Local Notation fault := (build_fault policy AllocationFailed).
  Local Notation fresh := fresh_sequence.
  Local Notation make := (assembled policy).
  Local Notation safe := (disposable policy typ).
  Local Notation action := (used policy empty none system).
  Local Notation operands := (list (ownership * Id)).
  Implicit Types (w : sequence_world Id) (rs : gmultiset Id) (args : operands).

  (* The nonempty group may yield a new, privately releasable row.
     Keep its full share until the consumer has made a strong reference
     or installed an exception. No row exists on allocation failure. *)
  Definition issued w args : api_result Id Id :=
    if over_budget policy args.*2 then Raised fault else Returned (fresh w).

  Definition received w rs args :=
    let remainder := debited rs args in
    if over_budget policy args.*2 then
      (⌜action args w (Raised fault) w⌝ ∗ state w remainder (Some fault))%I
    else
      (⌜action args w (Returned (fresh w)) (make args.*2 w)⌝ ∗
       ⌜safe w remainder args⌝ ∗
       state (make args.*2 w) (remainder ⊎ {[+ fresh w +]}) None ∗
       complete policy γ η w args ∗ root γ (fresh w))%I.

  Definition entry : binding Σ (grouping * operands) (api_result Id Id).
  Proof.
    refine {| run := λ q Φ, (∃ w rs loans,
      ⌜q.1 = ExplicitTuple ∧ q.2 ≠ [] ∧ covers loans (inputs Retain q.2)⌝ ∗
      state w rs None ∗ roots loans ∗ roots (inputs Transfer q.2) ∗
      (roots loans -∗ received w rs q.2 -∗ Φ (issued w q.2)))%I |}.
    iIntros (q Φ Ψ) "H Hk". iDestruct "H" as (w rs loans) "(%Hq & Hw & Hl & Hm & H)".
    iExists w, rs, loans. iFrame "Hw Hl Hm". iSplit; first done.
    iIntros "Hl Hr". iApply "Hk". by iApply ("H" with "Hl Hr").
  Defined.

  Theorem realize_entry : realizable entry.
  Proof.
    iIntros ([how args] Φ) "H".
    iDestruct "H" as (w rs loans) "(%Hok & Hw & Hl & Hm & Hk)".
    destruct Hok as [_ [Hne Hcover]].
    iDestruct (facts with "Hw") as %(Hc & Hclosed & Hroots & _ & Htyp & _).
    iDestruct (arguments_live policy γ η ρ empty none system typ w rs args loans Hcover
      with "Hw Hl Hm") as %[Hlive _].
    iExists (issued w args).
    destruct (over_budget policy args.*2) eqn:Hsize.
    - iMod (GroupBuilder.fail policy γ η ρ empty none system typ w rs args loans
        Hne Hsize Hcover with "Hw Hl Hm") as "(%Hused & Hw & Hl)".
      iModIntro. iApply ("Hk" with "Hl"). rewrite /received /= Hsize. by iFrame.
    - iMod (prepare policy γ η ρ empty none system typ w rs args loans
        Hne Hsize Hcover with "Hw Hl Hm") as "(%Hused & Hw & Hd & Ht & Hl)".
      have Hkept : ∀ x, x ∈ debited rs args -> live (sequence_heap w) x.
      { intros x Hx. apply Hroots. unfold debited in Hx. multiset_solver. }
      have Hsafe : safe w (debited rs args) args.
      { by apply disposable_after. }
      iModIntro. iApply ("Hk" with "Hl"). rewrite /received /= Hsize.
      iFrame "Hw Hd Ht". done.
  Qed.

  Lemma invoke w rs args loans :
    args ≠ [] -> covers loans (inputs Retain args) ->
    state w rs None -∗ roots loans -∗ roots (inputs Transfer args) -∗
    run entry (ExplicitTuple,args) (λ out,
      ⌜out = issued w args⌝ ∗ roots loans ∗ received w rs args)%I.
  Proof.
    iIntros (Hne Hcover) "Hw Hl Hm". iExists w, rs, loans.
    iSplit; first done. iFrame "Hw Hl Hm". by iIntros "$ $".
  Qed.
End Entry.
