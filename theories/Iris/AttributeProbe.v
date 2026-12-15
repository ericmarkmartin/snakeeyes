From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Attributes Methods AttributeHook Lookup.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods OperatorPhase ItemCalls
  LengthConversion ExceptionFilter CapturedMethod.

Section Generic.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable attrs : attribute_model W Id Slot E.
  Variable complex : Id -> Id -> effect W (option Id) E.
  Variable getter_probe : Slot -> Id -> Id -> effect W (option Id) E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation tag := (option (read_route Id Slot)).
  Local Notation entry := (binding Σ (Id * Id) (api_result (option Id) E)).
  Local Notation choice := (generic_probe_choice attrs).
  Local Notation step := (generic_probe_step complex getter_probe).

  Definition probe_binding read (paths : tag -> entry) :=
    item_selection read (λ route, match route with
    | Some MissingAttribute => pure_binding (λ _, None)
    | _ => paths route
    end).

  (* A known plain miss requires no exception or allocation. The other
     branches must implement the selected getter, obtain a new reference
     to the selected field or execute the general probe. *)
  Lemma implement_generic_probe read paths :
    item_choice_spec runtime hold hold choice read -∗
    (□ ∀ route, ⌜route ≠ Some MissingAttribute⌝ -∗
      selected_item_spec runtime hold hold (accepted_ref hold) choice
        (step route) route (paths route)) -∗
    item_call_spec runtime hold hold (accepted_ref hold)
      (generic_probe attrs complex getter_probe) (probe_binding read paths).
  Proof.
    iIntros "#Hread #Hpaths".
    iApply (implement_selection runtime hold hold (accepted_ref hold) choice step with "Hread").
    iIntros "!>" ([[value|d g|]|]); try by iApply "Hpaths".
    iIntros "!>" (x k w _) "Hx Hk Hw". iExists w. by iFrame.
  Qed.
End Generic.

Section Primary.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable model : attribute_hooks W Id Slot E.
  Variable base : lookup_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation methods := (hook_methods model).
  Local Notation missing := (is_missing base Attribute).
  Local Notation args := (Id * Id)%type.
  Local Notation result := (api_result Id E).
  Local Notation optional := (api_result (option Id) E).
  Local Notation refs := (success_refs hold).
  Local Notation spec := (item_call_spec runtime hold hold (accepted_ref hold)).
  Variable call : binding Σ (args * Id) result.
  Variable drop : binding Σ Id unit.
  Variable test : binding Σ E bool.
  Variable clear : binding Σ E unit.

  Definition custom_binding x name :=
    catch_binding (cleanup_binding (reindex_binding call (λ d, (d,x,name))) drop) test clear.

  Lemma run_custom_primary d x name w :
    saved_call_spec methods runtime hold call -∗
    drop_value_spec runtime hold (release_hook model) drop -∗
    exception_test_spec runtime missing test -∗
    exception_clear_spec runtime missing (clear_missing base) clear -∗
    hold d -∗ hold x -∗ hold name -∗ runtime w None -∗
    run_effect runtime (custom_binding x name) d (custom_primary model base d x name) w
      (λ out _, (hold x ∗ hold name) ∗ success_refs (accepted_ref hold) out).
  Proof.
    iIntros "#Hcall #Hdrop #Htest #Hclear Hd Hx Hname Hw".
    iApply (run_catch runtime missing (clear_missing base) hold
      (cleanup_binding (reindex_binding call (λ d, (d,x,name))) drop) test clear d w
      (cleanup (release_hook model) d (selected_call methods [name] d x))
      (hold x ∗ hold name)%I with "Htest Hclear").
    iApply (release_captured with "Hdrop").
    iPoseProof ("Hcall" $! (d,x) name w with "[Hd Hx] Hname Hw") as "H"; first by iFrame.
    iApply (run_effect_wand with "H"). iIntros (out after _) "([Hd Hx] & Hname & Hv)". by iFrame.
  Qed.

  Definition wrapper_test_spec (is_default : binding Σ Id bool) : iProp Σ :=
    (□ ∀ d w, hold d -∗ runtime w None -∗
      run is_default d (λ b, ⌜b = default_wrapper model w d⌝ ∗ hold d ∗ runtime w None))%I.

  Definition primary_binding (read : binding Σ Id (option Id)) (is_default : binding Σ Id bool)
      (probe : binding Σ args optional) : binding Σ args optional.
  Proof.
    refine {| run := λ a Φ, run read a.1 (λ found, match found with
    | None => run probe a Φ
    | Some d => run is_default d (λ builtin,
        if builtin then run drop d (λ _, run probe a Φ)
        else run (custom_binding a.1 a.2) d Φ)
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([d|]) "H"; last by iApply (run_wand with "H Hk").
    iApply (run_wand with "H"). iIntros ([|]) "H".
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply (run_wand with "H Hk").
    - by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_primary read is_default probe :
    capture_spec methods runtime hold getattribute_name read -∗
    wrapper_test_spec is_default -∗ spec (default_probe model) probe -∗
    saved_call_spec methods runtime hold call -∗
    drop_value_spec runtime hold (release_hook model) drop -∗
    exception_test_spec runtime missing test -∗
    exception_clear_spec runtime missing (clear_missing base) clear -∗
    spec (primary_probe model base) (primary_binding read is_default probe).
  Proof.
    iIntros "#Hread #Hwrapper #Hprobe #Hcall #Hdrop #Htest #Hclear !>" (x name w)
      "Hx Hname Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (found) "(%Hget & Hx & Hd & Hw)".
    rewrite /primary_probe -Hget. destruct found as [d|]; last by iApply ("Hprobe" with "Hx Hname Hw").
    iApply (run_wand is_default with "(Hwrapper Hd Hw)"). iIntros (b) "(-> & Hd & Hw)".
    destruct (default_wrapper model w d) eqn:Hwrapper.
    - iApply (run_wand drop with "(Hdrop Hd Hw)"). iIntros (u) "H".
      iDestruct "H" as (mid Hrelease) "Hw".
      iApply (run_wand probe with "(Hprobe Hx Hname Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hprobe) "H". iExists after. iFrame.
      iPureIntro. by exists mid.
    - iPoseProof (run_custom_primary d x name w
        with "Hcall Hdrop Htest Hclear Hd Hx Hname Hw") as "H".
      iApply (run_wand (custom_binding x name) with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[[[Hx Hname] Hv] Hw]". iExists after. by iFrame.
  Qed.
End Primary.
