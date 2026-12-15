From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods MethodArithmetic Lookup AttributeHook.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods OperatorPhase ItemCalls Loan
  MethodInvocation LengthConversion CapturedMethod FilteredLookup.

Section Dispatch.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable model : attribute_hooks W Id Slot E.
  Variable base : lookup_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation methods := (hook_methods model).
  Local Notation args := (Id * Id)%type.
  Local Notation result := (api_result Id E).
  Local Notation optional := (api_result (option Id) E).
  Local Notation refs := (success_refs hold).
  Local Notation spec := (item_call_spec runtime hold hold hold).
  Local Notation probe_spec := (item_call_spec runtime hold hold (accepted_ref hold)).

  Lemma implement_no_hook read :
    invocation_spec runtime hold
      (invoke_or methods getattribute_name (missing_primary model)) read -∗
    spec (no_hook model) (reindex_binding read (λ a, (a.1,[a.2]))).
  Proof.
    iIntros "#Hread !>" (x name w) "Hx Hname Hw".
    iPoseProof ("Hread" $! x [name] w with "Hx [Hname] Hw") as "H"; first by iFrame.
    iApply (run_effect_wand with "H"). iIntros (out after _) "(Hx & [Hname _] & Hv)". by iFrame.
  Qed.

  Variable call : binding Σ (args * Id) result.
  Variable probe : binding Σ args optional.
  Variable drop : binding Σ Id unit.

  Definition on_result d x name :=
    optional_binding (pure_binding id) (reindex_binding call (λ _, (d,x,name))).

  Definition with_fallback x name :=
    dependent_binding (λ d, chain_binding
      (reindex_binding probe (λ _, (x,name))) (on_result d x name)).

  (* A hit transfers the primary result directly. The fallback is
     prepared only after a miss, in the world left by the primary. *)
  Lemma run_fallback d x name hit w :
    saved_call_spec methods runtime hold call -∗
    hold d -∗ hold x -∗ hold name -∗ accepted_ref hold hit -∗ runtime w None -∗
    run_effect runtime (on_result d x name) hit (use_fallback model d x name hit) w
      (λ out _, hold d ∗ hold x ∗ hold name ∗ refs out).
  Proof.
    iIntros "#Hcall Hd Hx Hname Hhit Hw". destruct hit as [value|].
    - iExists w. by iFrame.
    - iPoseProof ("Hcall" $! (d,x) name w with "[Hd Hx] Hname Hw") as "H"; first by iFrame.
      iApply (run_effect_wand with "H"). iIntros (out after _) "([Hd Hx] & Hname & Hv)". by iFrame.
  Qed.

  Lemma run_captured_read d x name w :
    probe_spec (primary_probe model base) probe -∗
    saved_call_spec methods runtime hold call -∗
    drop_value_spec runtime hold (release_hook model) drop -∗
    hold d -∗ hold x -∗ hold name -∗ runtime w None -∗
    run_effect runtime (cleanup_binding (with_fallback x name) drop) d
      (cleanup (release_hook model) d (read_captured model base d x name)) w
      (λ out _, hold x ∗ hold name ∗ refs out).
  Proof.
    iIntros "#Hprobe #Hcall #Hdrop Hd Hx Hname Hw".
    iApply (release_captured with "Hdrop").
    iApply (run_chain runtime (reindex_binding probe (λ _, (x,name))) (on_result d x name) d
      (primary_probe model base x name) (use_fallback model d x name) w
      (λ out _, hold d ∗ hold x ∗ hold name ∗ success_refs (accepted_ref hold) out)%I
      with "[Hd Hx Hname Hw] []").
    - iApply (run_effect_frame runtime probe (x,name) (primary_probe model base x name) w
        (λ out _, hold x ∗ hold name ∗ success_refs (accepted_ref hold) out)%I
        with "Hd (Hprobe Hx Hname Hw)").
    - iIntros (e mid _) "(Hd & Hx & Hname & _)". by iFrame.
    - iIntros (hit mid _) "(Hd & Hx & Hname & Hhit) Hw".
      by iApply (run_fallback with "Hcall Hd Hx Hname Hhit Hw").
  Qed.

  Definition hook_binding (capture : binding Σ Id (option Id))
      (plain : binding Σ args result) : binding Σ args result.
  Proof.
    refine {| run := λ a Φ, run capture a.1 (λ found, match found with
    | Some d => run (cleanup_binding (with_fallback a.1 a.2) drop) d Φ
    | None => run plain a Φ
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([d|]) "H"; by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_hook capture plain :
    capture_spec methods runtime hold getattr_name capture -∗ spec (no_hook model) plain -∗
    probe_spec (primary_probe model base) probe -∗ saved_call_spec methods runtime hold call -∗
    drop_value_spec runtime hold (release_hook model) drop -∗
    spec (hook_read model base) (hook_binding capture plain).
  Proof.
    iIntros "#Hcapture #Hplain #Hprobe #Hcall #Hdrop !>" (x name w) "Hx Hname Hw".
    iApply (run_wand capture with "(Hcapture Hx Hw)"). iIntros (found) "(%Hget & Hx & Hd & Hw)".
    rewrite /hook_read -Hget. destruct found as [d|].
    - by iApply (run_captured_read with "Hprobe Hcall Hdrop Hd Hx Hname Hw").
    - by iApply ("Hplain" with "Hx Hname Hw").
  Qed.

  (* An implementation can select the hook for one family of receivers
     while retaining the original attribute operations on other types. *)
  Lemma install_hook (installed : W -> Id -> bool) unicode choose hook other :
    let tag := (λ x (_ : Id) w, installed w x) in
    item_choice_spec runtime hold hold tag choose -∗
    selected_item_spec runtime hold hold hold tag (hook_read model base) true hook -∗
    selected_item_spec runtime hold hold hold tag (get base Attribute) false other -∗
    strong_get_spec (hook_lookups model base installed) Attribute runtime unicode
      (pair_loan hold hold) hold (item_selection choose (λ b, if b then hook else other)).
  Proof.
    intros tag. iIntros "#Hchoose #Hhook #Hother !>" (x name w _) "[Hx Hname] Hw".
    iApply (run_wand choose with "(Hchoose Hx Hname Hw)").
    iIntros (b) "(-> & Hx & Hname & Hw)". unfold tag.
    rewrite /hook_lookups /=. destruct (installed w x) eqn:Hinstalled.
    - iApply (run_wand hook with "(Hhook [//] Hx Hname Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hstep) "[(Hx & Hname & Hv) Hw]".
      iExists after. by iFrame.
    - iApply (run_wand other with "(Hother [//] Hx Hname Hw)").
      iIntros (out) "H". iDestruct "H" as (after Hstep) "[(Hx & Hname & Hv) Hw]".
      iExists after. by iFrame.
  Qed.
End Dispatch.
