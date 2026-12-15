From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ExceptionFilter Lookup FilteredLookup.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Loan ItemCalls
  ExceptionFilter Lookup.

(* Logical inputs here can be two borrowed roots, class and name loans,
   or one joint permission supplied by a binding. Only a successful hit
   produces a new root. *)
Section Lookup.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable kind : lookup_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable borrow : O * O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation args := (O * O)%type.
  Local Notation result := (api_result (option O) E).
  Local Notation refs := (success_refs (accepted_ref hold)).
  Local Notation valid w k := (valid_key unicode kind w k).
  Local Notation direct := (direct_lookup model kind).
  Local Notation lookup := (optional_lookup model kind).
  Local Notation missing := (is_missing model kind).

  Definition strong_get_spec (read : binding Σ args (api_result O E)) : iProp Σ :=
    (□ ∀ x k w, ⌜valid w k⌝ -∗ borrow (x,k) -∗ runtime w None -∗
      run_effect runtime read (x,k) (get model kind x k) w
        (λ out _, borrow (x,k) ∗ success_refs hold out))%I.

  Definition strong_lookup_spec (read : binding Σ args result) : iProp Σ :=
    (□ ∀ x k w, ⌜valid w k⌝ -∗ borrow (x,k) -∗ runtime w None -∗
      run_effect runtime read (x,k) (lookup x k) w (λ out _, borrow (x,k) ∗ refs out))%I.

  Definition lookup_route_spec (select : binding Σ args bool) : iProp Σ :=
    (□ ∀ x k w, ⌜valid w k⌝ -∗ borrow (x,k) -∗ runtime w None -∗
      run select (x,k) (λ b, ⌜b = match direct w x with Some _ => true | None => false end⌝ ∗
        borrow (x,k) ∗ runtime w None))%I.

  Definition direct_lookup_spec (read : binding Σ args result) : iProp Σ :=
    (□ ∀ x k w probe, ⌜valid w k⌝ -∗ ⌜direct w x = Some probe⌝ -∗
      borrow (x,k) -∗ runtime w None -∗
      run_effect runtime read (x,k) (λ _, probe k) w (λ out _, borrow (x,k) ∗ refs out))%I.

  (* A direct probe already distinguishes absence from a failing
     callback. Only the ordinary getter is wrapped in an error filter. *)
  Definition lookup_binding (select : binding Σ args bool) (probe : binding Σ args result)
      (read : binding Σ args (api_result O E)) (test : binding Σ E bool)
      (clear : binding Σ E unit) :=
    item_selection select (λ b, if b then probe else catch_binding read test clear).

  Lemma run_slot_lookup read test clear x k w :
    valid w k -> direct w x = None ->
    strong_get_spec read -∗ exception_test_spec runtime missing test -∗
    exception_clear_spec runtime missing (clear_missing model) clear -∗
    borrow (x,k) -∗ runtime w None -∗
    run_effect runtime (catch_binding read test clear) (x,k) (lookup x k) w
      (λ out _, borrow (x,k) ∗ refs out).
  Proof.
    iIntros (Hvalid Hslot) "#Hread #Htest #Hclear Ha Hw".
    iPoseProof (run_catch runtime missing (clear_missing model) hold read test clear
      (x,k) w (get model kind x k) (borrow (x,k))
      with "Htest Hclear (Hread [//] Ha Hw)") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "H". iExists after. iFrame. iPureIntro.
    by apply (optional_slot _ _ _ _ _ _ _ Hslot).
  Qed.

  Lemma implement_optional select probe read test clear :
    lookup_route_spec select -∗ direct_lookup_spec probe -∗ strong_get_spec read -∗
    exception_test_spec runtime missing test -∗
    exception_clear_spec runtime missing (clear_missing model) clear -∗
    strong_lookup_spec (lookup_binding select probe read test clear).
  Proof.
    iIntros "#Hselect #Hprobe #Hread #Htest #Hclear !>" (x k w Hvalid) "Ha Hw".
    iApply (run_wand select with "(Hselect [//] Ha Hw)"). iIntros (b) "(-> & Ha & Hw)".
    destruct (direct w x) as [action|] eqn:Hroute.
    - rewrite /run_effect /optional_lookup Hroute.
      by iApply ("Hprobe" $! x k w action with "[//] [//] Ha Hw").
    - by iApply (run_slot_lookup read test clear x k w Hvalid Hroute
        with "Hread Htest Hclear Ha Hw").
  Qed.

  Lemma implement_slot_only read test clear :
    (∀ x w, direct w x = None) ->
    strong_get_spec read -∗ exception_test_spec runtime missing test -∗
    exception_clear_spec runtime missing (clear_missing model) clear -∗
    strong_lookup_spec (catch_binding read test clear).
  Proof.
    intros Hslot. iIntros "#Hread #Htest #Hclear !>" (x k w Hvalid) "Ha Hw".
    by iApply (run_slot_lookup read test clear x k w Hvalid (Hslot x w)
      with "Hread Htest Hclear Ha Hw").
  Qed.
End Lookup.

Section Items.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable left right hold : O -> iProp Σ.

  Lemma item_get_exact read :
    strong_get_spec model Item runtime unicode (pair_loan left right) hold read ⊣⊢
    item_call_spec runtime left right hold (get model Item) read.
  Proof.
    iSplit.
    - iIntros "#H !>" (x k w) "Hx Hk Hw".
      iApply (run_effect_wand with "(H [//] [Hx Hk] Hw)"); first by iFrame.
      iIntros (out after _) "[[Hx Hk] Ho]". by iFrame.
    - iIntros "#H !>" (x k w _) "[Hx Hk] Hw".
      iApply (run_effect_wand with "(H Hx Hk Hw)").
      iIntros (out after _) "(Hx & Hk & Ho)". by iFrame.
  Qed.
End Items.
