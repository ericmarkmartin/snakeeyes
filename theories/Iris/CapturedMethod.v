From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Attributes Methods.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership Attributes Methods
  OperatorPhase ItemCalls Loan LengthConversion.

(* A captured raw descriptor and a prepared call target are different
   permissions. Its class field can be replaced before preparation.
   Preparation consults the descriptor and receiver in the current world. *)
Section Saved.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable target : method_target Id -> iProp Σ.
  Local Notation pair := (Id * Id)%type.
  Local Notation result := (api_result Id E).
  Local Notation prepared := (api_result (method_target Id) E).
  Local Notation attrs := (method_attrs methods).

  Definition capture_spec key (capture : binding Σ Id (option Id)) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run capture x (λ value,
      ⌜value = find_special attrs key w x⌝ ∗ hold x ∗ accepted_ref hold value ∗ runtime w None))%I.

  Definition saved_call_spec :=
    item_call_spec runtime (pair_loan hold hold) hold hold
      (λ a name, selected_call methods [name] a.1 a.2).

  Definition saved_binding (prepare : binding Σ pair prepared)
      (call : Id -> binding Σ (method_target Id) result)
      (drop : binding Σ (method_target Id) unit) :=
    dependent_binding (λ a : pair * Id, method_binding
      (reindex_binding prepare fst) (call a.2) drop).

  Lemma implement_saved_call prepare call drop :
    item_call_spec runtime hold hold target (prepare_target methods) prepare -∗
    (□ ∀ name, target_call_spec methods runtime hold target [name] (call name)) -∗
    target_drop_spec methods runtime target drop -∗
    saved_call_spec (saved_binding prepare call drop).
  Proof.
    iIntros "#Hprepare #Hcall #Hdrop !>" ([d x] name w) "[Hd Hx] Hname Hw".
    iApply (run_chain runtime (reindex_binding prepare fst) (cleanup_binding (call name) drop)
      (d,x,name) (prepare_target methods d x)
      (λ t, cleanup (drop_target methods) t (invoke_target methods [name] t)) w
      (λ out _, hold name ∗ hold d ∗ hold x ∗ success_refs target out)%I
      with "[Hd Hx Hname Hw] []").
    - iApply (run_effect_frame runtime prepare (d,x) (prepare_target methods d x) w
        (λ out _, hold d ∗ hold x ∗ success_refs target out)%I
        with "Hname (Hprepare Hd Hx Hw)").
    - iIntros (e mid _) "(Hname & Hd & Hx & _)". by iFrame.
    - iIntros (t mid _) "(Hname & Hd & Hx & Ht) Hw".
      iPoseProof (call_and_release methods runtime hold target [name] (call name) drop t mid
        with "(Hcall) Hdrop Ht [Hname] Hw") as "H"; first by iFrame.
      iApply (run_effect_wand with "H"). iIntros (out after _) "[[Hname _] Hv]". by iFrame.
  Qed.

  (* A getter can fail before producing any target. On success its
     result already accounts for the receiver and takes only the name. *)
  Lemma prepare_saved_getter get :
    (∀ w d x, direct_target methods d x w = None) ->
    (□ ∀ f, hold f -∗ target (Target f None)) -∗
    item_call_spec runtime hold hold hold (descriptor_value attrs) get -∗
    item_call_spec runtime hold hold target (prepare_target methods)
      (chain_binding get (pure_binding (λ f, Target f None))).
  Proof.
    intros Hgeneral. iIntros "#Htarget #Hget !>" (d x w) "Hd Hx Hw".
    rewrite /run_effect /prepare_target Hgeneral.
    iApply (run_chain runtime get (pure_binding (λ f, Target f None)) (d,x)
      (descriptor_value attrs d x) (λ f, succeed (Target f None)) w
      (λ out _, hold d ∗ hold x ∗ success_refs hold out)%I
      with "(Hget Hd Hx Hw) []").
    - iIntros (e mid _) "($ & $ & _)".
    - iIntros (f mid _) "(Hd & Hx & Hf) Hw". iApply (run_succeed with "Hw").
      iFrame "Hd Hx". by iApply "Htarget".
  Qed.
End Saved.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id} {W Slot E : Type}.
  Variable attrs : attribute_model W Id Slot E.
  Variable γ : object_names.

  Definition capture_roots (roots : gmultiset Id) (found : option Id) :=
    match found with Some d => roots ⊎ {[+ d +]} | None => roots end.

  Lemma capture_from_graph key x w roots :
    let value := find_special attrs key w x in
    object_store γ (graph attrs w) roots ==∗
      object_store γ (graph attrs w) (capture_roots roots value) ∗ accepted_ref (root γ) value.
  Proof.
    iIntros (value) "Hs". unfold value. destruct (find_special attrs key w x) eqn:Hfield;
      last by iFrame. by iApply (root_special_method _ _ _ _ _ _ _ Hfield with "Hs").
  Qed.
End Graph.

Section Cleanup.
  Context {Σ : gFunctors} {W O E R : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  (* Resources independent of the world can cross the cleanup even
     though the previously observed heap shape need not survive. *)
  Lemma release_captured call drop obj action w (P : api_result R E -> iProp Σ) :
    drop_value_spec runtime hold release drop -∗
    run_effect runtime call obj action w (λ out _, hold obj ∗ P out) -∗
    run_effect runtime (cleanup_binding call drop) obj (cleanup release obj action)
      w (λ out _, P out).
  Proof.
    iIntros "#Hdrop Hcall". iApply (run_cleanup with "Hcall").
    iIntros (out mid _) "[Hobj HP] Hw".
    iApply (run_wand with "(Hdrop Hobj Hw)"). iIntros (u) "H".
    iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.
End Cleanup.
