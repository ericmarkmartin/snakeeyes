From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Attributes Lookup MethodOverload Subscript.
From SnakeEyes.Iris Require Import Argument Contract Effects Methods OperatorPhase Loan ItemCalls
  FilteredLookup MethodOverload ClassSubscript.

Section Named.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable lookups : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable borrow : O * O -> iProp Σ.
  Variable hold : O -> iProp Σ.

  (* Resolve the receiver and interned name before the lookup. The facts
     about the receiver's class and name are indexed by this world only.
     The loan must be returnable even if a callback mutates that class. *)
  Definition named_loan_spec (select : W -> O -> O -> Prop) name
      (prepare : binding Σ O (O * O)) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run prepare x (λ args,
      ⌜select w x args.1 ∧ args.2 = name ∧ unicode w name⌝ ∗
      borrow args ∗ (borrow args -∗ hold x) ∗ runtime w None))%I.

  Lemma implement_named (select : W -> O -> O -> Prop) name (action : O -> effect W (option O) E)
      prepare read :
    (∀ x y w out after, select w x y ->
      optional_lookup lookups Attribute y name w out after -> action x w out after) ->
    named_loan_spec select name prepare -∗
    strong_lookup_spec lookups Attribute runtime unicode borrow hold read -∗
    □ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime (loan_binding prepare read) x (action x) w
        (λ out _, hold x ∗ success_refs (accepted_ref hold) out).
  Proof.
    intros Haction. iIntros "#Hprepare #Hread !>" (x w) "Hx Hw".
    iApply (run_wand prepare with "(Hprepare Hx Hw)").
    iIntros ([y key]) "(%Hpair & Ha & Hclose & Hw)".
    simpl in Hpair. destruct Hpair as (Hselect & -> & Hname).
    iApply (run_wand read with "(Hread [//] Ha Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[[Ha Hv] Hw]".
    iExists after. iFrame "Hw Hv". iSplit; last by iApply "Hclose".
    iPureIntro. by eapply Haction; eassumption.
  Qed.

  Lemma implement_class_getitem {m} (model : subscript_model W O E m) name prepare read :
    class_getitem model = class_lookup_from lookups name ->
    named_loan_spec (λ _ x y, x = y) name prepare -∗
    strong_lookup_spec lookups Attribute runtime unicode borrow hold read -∗
    class_getitem_spec model runtime hold (loan_binding prepare read).
  Proof.
    intros Hclass. iIntros "#Hp #Hr".
    iApply (implement_named (λ _ x y, x = y) name (class_getitem model) prepare read
      with "Hp Hr"). intros x y w out after ->. by rewrite Hclass.
  Qed.

  Context `{!EqDecision O, !Countable O} {Slot : Type}.
  Variable attrs : attribute_model W O Slot E.
  Variable interned : list Z -> O.

  Definition current_type w x y :=
    ∃ d, object_at (graph attrs w) x d ∧ class_id d = y.

  Lemma implement_operator_lookup (model : overload_model W O E) key prepare read :
    read_class_operator model key = class_operator attrs lookups interned key ->
    named_loan_spec current_type (interned key) prepare -∗
    strong_lookup_spec lookups Attribute runtime unicode borrow hold read -∗
    class_operator_spec model key runtime hold (loan_binding prepare read).
  Proof.
    intros Hclass. iIntros "#Hp #Hr".
    iApply (implement_named current_type (interned key) (read_class_operator model key)
      prepare read with "Hp Hr").
    intros x y w out after (d & Hx & <-) Hread. rewrite Hclass. by exists d.
  Qed.
End Named.

Section Interned.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable hold : O -> iProp Σ.

  (* The receiver itself and a name available to the runtime in every
     world require no separate class-lookup binding. *)
  Lemma interned_loan name :
    (∀ w, unicode w name) ->
    ⊢ named_loan_spec runtime unicode (pair_loan hold no_loan) hold (λ _ x y, x = y)
      name (reindex_binding identity_binding (λ x, (x,name))).
  Proof.
    intros Hname. iIntros "!>" (x w) "Hx Hw". iFrame "Hw".
    iSplit; first by iPureIntro; repeat split. iSplitL "Hx"; first by iFrame.
    by iIntros "[$ _]".
  Qed.
End Interned.
