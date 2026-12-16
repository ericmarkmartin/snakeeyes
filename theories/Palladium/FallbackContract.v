From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup Attributes Methods
  AttributeHook Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Interop ItemCalls Loan FilteredLookup AttributeHook.
From SnakeEyes.Palladium Require Import ParticipantSum DescriptorContract FallbackControl
  FallbackRuns FallbackHooks.

Section Hooks.
  Context {W Slot E Frame Native C K : Type} `{Countable Id}.
  Variable attrs : attribute_model W Id Slot E.
  Variable reject : Id.
  Variable base : lookup_model W Id E.
  Variable installed : W -> Id -> bool.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation m := (stack_semantics p).
  Local Notation calls := (call m).
  Local Notation choose := (select_hooks attrs reject).
  Local Notation matches := (is_missing base Attribute).
  Local Notation clear := (clear_missing base).
  Local Notation hooks := (function_hooks attrs reject base calls).
  Local Notation field := (find_special attrs).
  Local Notation tag := (λ x (_ : Id) w, installed w x).
  Variable member : participant_embedding (fallback_service choose matches clear) (program_part p).
  Variable service : Id.

  (* Only the selected family must have this profile. Outside it the
     caller can retain ordinary lookup, another hook or a custom API. *)
  Definition known_hook :=
    ∀ x n w, installed w x = true ->
      select p service [x;n] w = member_label member tt ∧
      live (graph attrs w) x ∧
      ∃ f, field getattribute_name w x = Some f ∧
        ∀ d e mid u, field getattr_name w x = Some d ->
          calls f [x;n] w (Raised e) mid -> matches e = true -> clear e mid u ->
          live (graph attrs u) x.

  Hypothesis known : known_hook.

  Lemma installed_call x n w r t :
    installed w x = true ->
    calls service [x;n] w r t <-> hook_read hooks base x n w r t.
  Proof.
    intros Hok. destruct (known x n w Hok) as (Hsel & Hx & f & Hp & Hkeep).
    rewrite (selected_fallback choose matches clear p member tt _ _ _ Hsel).
    exact (fallback_hook attrs reject base calls x n w f r t Hp Hx Hkeep).
  Qed.

  Context {Σ : gFunctors}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable entry : binding Σ (Id * list Id) (api_result Id E).
  Local Notation state := (registered_state runtime hold service).
  Local Notation read := (registered_pair service entry).
  Local Notation branch op b := (selected_item_spec state hold hold hold tag op b).

  Theorem installed_contract :
    call_spec m runtime hold entry -∗ branch (hook_read hooks base) true read.
  Proof.
    iIntros "#Hcall".
    iPoseProof (pair_service m runtime hold service entry (λ x n, calls service [x;n])
      (λ _ _ _ _ _ Hrun, Hrun) with "Hcall") as "#Hread".
    iIntros "!>" (x n w Htag) "Hx Hn Hw".
    iApply (run_wand read with "(Hread Hx Hn Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hloans Hw]". iExists after. iFrame.
    by iPureIntro; apply installed_call.
  Qed.

  Theorem installed_lookup unicode decide other :
    call_spec m runtime hold entry -∗ item_choice_spec state hold hold tag decide -∗
    branch (get base Attribute) false other -∗
    strong_get_spec (hook_lookups hooks base installed) Attribute state unicode
      (pair_loan hold hold) hold (item_selection decide (λ b, if b then read else other)).
  Proof.
    iIntros "Hcall Hdecide Hother".
    iApply (install_hook hooks base state hold installed unicode decide read other
      with "Hdecide [Hcall] Hother").
    by iApply (installed_contract with "Hcall").
  Qed.
End Hooks.
