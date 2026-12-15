From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length Indexed IndexDispatch.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods ItemCalls.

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
  Local Notation result := (api_result R E).
  Local Notation entry := (binding Σ args result).
  Local Notation count := (binding Σ X (api_result (length_value m) E)).
  Local Notation path := (λ a, index_path model (op a) (obj a)).
  Local Notation body := (λ t a i, index_body model (op a) (obj a) (invoke a) i t).
  Local Notation spec := (item_call_spec runtime loan no_loan owns).
  Local Notation selected := (selected_item_spec runtime loan no_loan owns path).

  Definition adjust_length_spec (measure : count) : iProp Σ :=
    (□ ∀ x w, ⌜has_seq_length model w (obj x) = true⌝ -∗ loan x -∗ runtime w None -∗
      run_effect runtime measure x (seq_length model (obj x)) w (λ _ _, loan x))%I.

  Definition adjust_binding (measure : count) (call : entry) : entry :=
    dependent_binding (λ a : args, chain_binding (reindex_binding measure fst)
      (reindex_binding call (λ n, (a.1, (a.2 + length_Z n)%Z)))).

  Lemma implement_adjust measure call :
    adjust_length_spec measure -∗ spec invoke call -∗
    selected (body ViaLength) ViaLength (adjust_binding measure call).
  Proof.
    iIntros "#Hmeasure #Hcall !>" (x i w Hroute) "Hx _ Hw".
    apply path_length in Hroute as (_ & _ & Hlen).
    iApply (run_chain runtime (reindex_binding measure fst)
      (reindex_binding call (λ n, (x,(i + length_Z n)%Z))) (x,i)
      (seq_length model (obj x)) (λ n, invoke x (i + length_Z n)%Z) w
      (λ _ _, loan x) with "(Hmeasure [//] Hx Hw) []").
    - iIntros (e mid _) "Hx". by iFrame.
    - iIntros (n mid _) "Hx Hw".
      iApply ("Hcall" $! x (i + length_Z n)%Z mid with "Hx [] Hw"). done.
  Qed.

  Definition index_steps (fail : entry) (measure : count) (call : entry) tag :=
    match tag with
    | MissingIndex => fail
    | DirectIndex => call
    | ViaLength => adjust_binding measure call
    end.

  Definition index_dispatch_spec := spec
    (λ a, dispatch_index model (op a) (obj a) (invoke a)).

  Lemma implement_index_dispatch read fail measure call :
    item_choice_spec runtime loan no_loan path read -∗
    selected (body MissingIndex) MissingIndex fail -∗
    adjust_length_spec measure -∗ spec invoke call -∗
    index_dispatch_spec (item_selection read (index_steps fail measure call)).
  Proof.
    iIntros "#Hread #Hfail #Hlength #Hcall".
    iApply (implement_selection runtime loan no_loan owns path body _ _ with "Hread []").
    iIntros "!>" (tag). destruct tag.
    - iExact "Hfail".
    - iApply (selected_item runtime loan no_loan owns path invoke _ _ with "Hcall").
    - by iApply (implement_adjust with "Hlength Hcall").
  Qed.
End Index.

Section Sequence.
  Context {Σ : gFunctors} {W O E : Type} {m : Z}.
  Variable model : sequence_model W O E m.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation items := (item_call_spec runtime hold no_loan hold).
  Local Notation updates := (item_call_spec runtime (writing hold) no_loan no_loan).

  Lemma implement_sequence_read entry :
    index_dispatch_spec model runtime hold hold (λ _, Fetch) id (read_item model) entry -∗
    items (λ x i w, sequence_read model x w i) entry.
  Proof.
    iIntros "#H !>" (x i w) "Hx Hi Hw".
    iApply (run_wand entry with "(H Hx Hi Hw)"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
    iPureIntro. by apply index_exact.
  Qed.

  Lemma implement_sequence_write entry :
    index_dispatch_spec model runtime (writing hold) no_loan
      (λ a, match a.2 with Some _ => Assign | None => Delete end) fst
      (λ a, write_item model a.2 a.1) entry -∗
    updates (λ a i w, sequence_write model a.2 a.1 w i) entry.
  Proof.
    iIntros "#H !>" (a i w) "Hx Hi Hw".
    iApply (run_wand entry with "(H Hx Hi Hw)"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
    iPureIntro. by apply index_exact.
  Qed.
End Sequence.
