From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text VectorArguments Evaluation Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument ItemCalls Interop.
From SnakeEyes.Palladium Require Import ParameterPlan ParameterCall ParameterOwnership
  KeywordPack KeywordDynamic.

Section Loans.
  Context {Σ : gFunctors} {W Id Frame Native : Type}.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Variable report : call_packet Id -> W -> Id -> W -> Prop.
  Variable m : call_semantics W Id Id Frame Native.
  Variable release : list Id -> option Id -> W -> W -> Prop.
  Variable fallback : Id -> vector_args Id -> effect W Id Id.
  Local Notation selected := (selected_packet tm signature).
  Local Notation apply := (keyword_service tm signature report m release fallback).
  Local Notation res := (api_result Id Id).
  Local Notation inputs := (Id * vector_args Id)%type.
  Local Notation service := (binding Σ inputs res).
  Local Notation read := (binding Σ inputs (option (call_packet Id))).
  Local Notation entry := (binding Σ (call_packet Id) res).
  Local Notation close := (binding Σ (call_packet Id) unit).
  Local Notation refs := (positional_refs hold).

  Definition supplied_refs args :=
    refs (vector_values args ++ vector_keys args).
  Definition default_refs q :=
    refs (defaults (packet_args q)).
  Lemma supplied_packet q :
    packet_loans hold q ⊣⊢ hold (packet_function q) ∗
      supplied_refs (arguments (packet_args q)) ∗ default_refs q.
  Proof.
    rewrite /packet_loans /supplied_refs /default_refs /parameter_values /positional_refs
      !big_sepL_app.
    by iSplit; [iIntros "(Hf & Ha & Hb & Hc)"|iIntros "(Hf & [Ha Hb] & Hc)"]; iFrame.
  Qed.

  (* Read the declaration only at entry. Acquiring independent
     default roots at that point permits arbitrary callee mutations,
     including replacing the function's own defaults during the call. *)
  Definition read_signature_spec (inspect : read) : iProp Σ :=
    (□ ∀ f args w, hold f -∗ supplied_refs args -∗ runtime w None -∗
      run inspect (f,args) (λ p, ⌜p = selected w f args⌝ ∗
        hold f ∗ supplied_refs args ∗ runtime w None ∗
        match p with Some q => default_refs q | None => emp end))%I.
  Definition drop_defaults_spec (drop : close) : iProp Σ :=
    (□ ∀ q w err, default_refs q -∗ runtime w err -∗
      run drop q (λ _, ∃ u, ⌜release_defaults release q err w u⌝ ∗ runtime u err))%I.
  Definition unknown_call_spec :=
    selected_item_spec runtime hold supplied_refs hold
      (λ f args w, selected w f args) fallback None.

  Definition dynamic_binding (inspect : read) (call : entry) (drop : close) (other : service) :=
    item_selection inspect (λ p, match p with
    | Some q => reindex_binding (cleanup_binding call drop) (λ _, q)
    | None => other
    end).

  Theorem implement_keyword_service inspect call drop other :
    read_signature_spec inspect -∗
    parameter_spec runtime hold tm (declared_signature signature) report m call -∗
    drop_defaults_spec drop -∗ unknown_call_spec other -∗
    item_call_spec runtime hold supplied_refs hold apply (dynamic_binding inspect call drop other).
  Proof.
    iIntros "#Hread #Hcall #Hdrop #Hother !>" (f args w) "Hf Hargs Hw".
    iApply (run_wand inspect with "(Hread Hf Hargs Hw)").
    iIntros (choice) "(-> & Hf & Hargs & Hw & Hdefaults)".
    rewrite /keyword_service. destruct (selected w f args) as [q|] eqn:Hchoice.
    - apply selected_exact in Hchoice as (Hvalid & <- & <-).
      iAssert (packet_loans hold q) with "[Hf Hargs Hdefaults]" as "Hrefs".
      { rewrite supplied_packet. by iFrame. }
      iApply (run_cleanup runtime call drop q (parameter_call report m q)
        (release_defaults release) w _ _ with "(Hcall [//] Hrefs Hw)").
      iIntros (r u _) "[Hrefs Hr] Hu". iEval (rewrite supplied_packet) in "Hrefs".
      iDestruct "Hrefs" as "(Hf & Hargs & Hdefaults)".
      iApply (run_wand drop with "(Hdrop Hdefaults Hu)").
      iIntros (_) "H". iDestruct "H" as (t Hrelease) "Ht". iExists t. by iFrame.
    - by iApply ("Hother" with "[//] Hf Hargs Hw").
  Qed.
End Loans.
