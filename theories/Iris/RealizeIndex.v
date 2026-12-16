From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length Indexed IndexDispatch.
From SnakeEyes.Iris Require Import Contract Effects ItemCalls IndexDispatch StorageRead
  Realization RealizeEffects WithIterator.

Section Choice.
  Context {Σ : gFunctors} {W E X K R T : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable left : X -> iProp Σ.
  Variable right : K -> iProp Σ.
  Variable owns : R -> iProp Σ.
  Variable tag : X -> K -> W -> T.
  Local Notation entry := (binding Σ (X * K) (api_result R E)).

  Definition inspect := storage_read runtime (λ w (a : X * K), Some (tag a.1 a.2 w)).
  Definition select (steps : T -> entry) := item_selection inspect steps.

  Lemma inspect_contract : ⊢ item_choice_spec runtime left right tag inspect.
  Proof.
    iIntros "!>" (x k w) "Hx Hk Hw".
    iExists w,None,(tag x k w). iFrame "Hw". iSplit; first done.
    iIntros "Hw". by iFrame.
  Qed.

  Lemma implement steps entries :
    (□ ∀ t, selected_item_spec runtime left right owns tag (steps t) t (entries t)) -∗
    item_call_spec runtime left right owns
      (λ x k w, steps (tag x k w) x k w) (select entries).
  Proof.
    iIntros "Hsteps". iApply (implement_selection runtime left right owns tag steps
      inspect entries with "[] Hsteps"). iApply inspect_contract.
  Qed.

  Lemma realize_select steps :
    (forall t, realizable (steps t)) -> realizable (select steps).
  Proof.
    iIntros (Hsteps a Φ) "H".
    iMod (realize_storage_read _ _ a _ with "H") as (t) "H".
    by iApply (Hsteps t a).
  Qed.
End Choice.

Section Index.
  Context {Σ : gFunctors} {W O E X R : Type} {m : Z}.
  Variable model : sequence_model W O E m.
  Variable runtime : W -> option E -> iProp Σ.
  Variable loan : X -> iProp Σ.
  Variable owns : R -> iProp Σ.
  Variable op : X -> sequence_action.
  Variable obj : X -> O.
  Variable invoke : X -> Z -> effect W R E.
  Local Notation args := (X * Z)%type.
  Local Notation entry := (binding Σ args (api_result R E)).
  Variable fail call : entry.
  Variable measure : binding Σ X (api_result (length_value m) E).
  Local Notation path := (λ a, index_path model (op a) (obj a)).
  Local Notation missing := (λ a i, index_body model (op a) (obj a) (invoke a) i MissingIndex).

  Definition dispatch := select runtime path (index_steps fail measure call).

  Lemma realize_adjust :
    realizable measure -> realizable call -> realizable (adjust_binding measure call).
  Proof.
    intros Hmeasure Hcall. apply realize_dependent. intros a.
    apply realize_chain; by apply realize_reindex.
  Qed.

  Lemma realize_dispatch :
    realizable fail -> realizable call -> realizable measure -> realizable dispatch.
  Proof.
    intros Hfail Hcall Hmeasure. apply realize_select. intros []; first done.
    - exact Hcall.
    - by apply realize_adjust.
  Qed.

  Lemma implementation :
    selected_item_spec runtime loan no_loan owns path missing MissingIndex fail -∗
    adjust_length_spec model runtime loan obj measure -∗
    item_call_spec runtime loan no_loan owns invoke call -∗
    index_dispatch_spec model runtime loan owns op obj invoke dispatch.
  Proof.
    iIntros "Hfail Hmeasure Hcall".
    iApply (implement_index_dispatch model runtime loan owns op obj invoke _ _ _ _
      with "[] Hfail Hmeasure Hcall"). iApply inspect_contract.
  Qed.
End Index.
