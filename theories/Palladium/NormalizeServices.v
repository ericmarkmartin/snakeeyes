From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionLower
  ExpressionOwnership ExpressionBoundary SortServices Block BlockTyping RootCoverage
  SegmentOperands Normalize NormalizeState NormalizeLedger NormalizeOperands.

Section Services.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable policy : call_policy.
  Local Notation frame := (private_roots extra).
  Local Notation source := (services api table locals.*2 γ heap frame policy).
  Local Notation ledger := (tracks (Name:=Name) table locals.*2).
  Local Notation state := (workspace Name (datum Id)).
  Local Notation values := (list (datum Id)).

  Definition binding_services bs stmt (env : state) w :=
    ∀ program, emit_bindings bs (frame_layout table env) stmt = Some program ->
      block_services api table γ heap frame policy program env.*2 w.

  (* The suffix may use both the generated results and retained
     temporaries. Its service proofs are required only on successful
     executions of the prefix in the actual intermediate world. *)
  Definition services_plan {A} (p : plan Name A) code
      (R : slot_relation Name (datum Id) A values) n before stack :=
    ∀ rest w tail stmt,
      ledger before stack -> source stack (code ++ rest) w ->
      (∀ after current u, grows n before (unused (p n)) after ->
        R (unused (p n)) after (result_slot (p n)) current ->
        ledger after current -> source current rest u ->
        binding_services tail stmt after u) ->
      binding_services (statements (p n) ++ tail) stmt before w.

  Lemma services_existing {A} (i : A) R n before stack :
    R n before i stack -> services_plan (existing i) [] R n before stack.
  Proof.
    intros Hi rest w tail stmt Hledger Hservices Hk.
    apply (Hk before stack); [apply grows_refl|done|done|done].
  Qed.

  Lemma services_splice {A B} (p : plan Name A) (q : A -> plan Name B)
      first next R S n before stack :
    services_plan p first R n before stack ->
    (∀ mid current, grows n before (unused (p n)) mid ->
      R (unused (p n)) mid (result_slot (p n)) current ->
      services_plan (q (result_slot (p n))) next S (unused (p n)) mid current) ->
    services_plan (splice p q) (first ++ next) S n before stack.
  Proof.
    intros Hp Hq rest w tail stmt Hledger Hservices Hk.
    cbn [splice statements unused result_slot] in Hk |- *.
    rewrite -app_assoc in Hservices. rewrite -app_assoc.
    eapply Hp; [done|exact Hservices|]. intros mid current u Hgrow Hr Hmid Hrest.
    eapply (Hq _ _ Hgrow Hr); [exact Hmid|exact Hrest|].
    intros after last t Hmore Hs. eapply Hk; last exact Hs. by eapply grows_trans.
  Qed.

  (* The source holds its operands and a stack suffix. The generated
     body reconstructs the operands from locals and can use the same
     service proof, even when several operands have equal identities. *)
  Lemma services_assign rhs op args stack n before :
    arity op = length args ->
    segment_for api table locals before rhs op args ->
    services_plan (assign rhs) [op] (saved_one stack) n before (rev args ++ stack).
  Proof.
    intros Hlen Hsegment rest w tail stmt Hledger [Hsupport Hnext] Hk program Hemit.
    apply bind_Some in Hemit as (ops & Hops & Hbody).
    apply fmap_Some in Hbody as (suffix & Hsuffix & ->).
    destruct (Hsegment _ Hops) as (prefix & actual & -> & Hloads & Harity & Hservice & Hsame).
    have Hactual : arity actual = length args by rewrite Harity.
    destruct (instruction_inputs api table locals.*2 op args stack Hlen) as [Haction Hdrop].
    rewrite /owns_operation Haction in Hsupport. rewrite Haction Hdrop in Hnext.
    split.
    - eapply operand_services; [exact Hloads|done|].
      rewrite Hservice Hsame. intros Hneed.
      iApply (support_covered _ _ _ _ _ _ _ Hledger). iApply (Hsupport Hneed).
    - intros v u Hrun. apply (loads_segment _ _ _ _ _ _ _ _ _ Hloads Hactual) in Hrun.
      rewrite Hsame in Hrun. specialize (Hnext _ _ Hrun).
      refine (Hk ((inr n,v)::before) (v::stack) u _ _ _ Hnext suffix Hsuffix).
      + apply fresh_stored.
      + exists v. split; first done. apply fresh_stored.
      + by apply (tracks_store _ _ _ _ args).
  Qed.
End Services.
