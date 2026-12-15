From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Contract Reference OptionalObject Publication
  Ownership Size GraphRead Realization.

Section Handles.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.

  Definition graph_handle := logical_handle (root γ).
  Definition graph_reference := optional_owned (@eq (option Id)) graph_handle.

  Lemma reference_exact obj v :
    graph_reference obj v ⊣⊢ ⌜v = obj⌝ ∗ indicator_root γ id obj.
  Proof.
    destruct obj as [x|]; last by rewrite /graph_reference /= right_id.
    iSplit.
    - iDestruct 1 as (p ->) "[-> $]". done.
    - iIntros "[-> H]". iExists x. by iFrame.
  Qed.

  (* Only a current live identity may be promoted. Allocation of the
     new root appears explicitly in the authority given to the client. *)
  Definition graph_pin : binding Σ (option Id) (option Id).
  Proof.
    refine {| run := λ v Φ, match v with
      | None => Φ None
      | Some x => (∃ h rs, object_store γ h rs ∗ ⌜live h x⌝ ∗
          (object_store γ h (rs ⊎ {[+ x +]}) -∗ root γ x -∗ Φ (Some x)))%I
      end |}.
    iIntros ([x|] Φ Ψ) "H Hk"; last by iApply "Hk".
    iDestruct "H" as (h rs) "(Hs & %Hx & H)".
    iExists h, rs. iFrame. iSplit; first done.
    iIntros "Hs Hx". iApply "Hk". by iApply ("H" with "Hs Hx").
  Defined.

  Lemma realize_pin : realizable graph_pin.
  Proof.
    iIntros ([x|] Φ) "H"; last by iExists None.
    iDestruct "H" as (h rs) "(Hs & %Hx & Hk)".
    iMod (root_acquire _ _ _ _ Hx with "Hs") as "[Hs Hx]".
    iModIntro. iExists (Some x). by iApply ("Hk" with "Hs Hx").
  Qed.

  (* This profile drops the reference and defers collection. *)
  Definition graph_drop : binding Σ (option Id) unit.
  Proof.
    refine {| run := λ v Φ, match v with
      | None => Φ tt
      | Some x => (∃ h rs, object_store γ h rs ∗ root γ x ∗
          (object_store γ h (rs ∖ {[+ x +]}) -∗ Φ tt))%I
      end |}.
    iIntros ([x|] Φ Ψ) "H Hk"; last by iApply "Hk".
    iDestruct "H" as (h rs) "(Hs & Hx & H)".
    iExists h, rs. iFrame. iIntros "Hs". by iApply "Hk"; iApply "H".
  Defined.

  Lemma realize_drop : realizable graph_drop.
  Proof.
    iIntros ([x|] Φ) "H"; last by iExists tt.
    iDestruct "H" as (h rs) "(Hs & Hx & Hk)".
    iMod (root_release with "Hs Hx") as "Hs".
    iModIntro. iExists tt. by iApply "Hk".
  Qed.

  Context {W : Type}.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option Id -> iProp Σ.
  Local Notation runtime := (graph_runtime heap γ id rest).

  Lemma graph_promote_spec :
    ⊢ promote_spec runtime (@eq (option Id)) graph_handle
      (λ w, live (heap w)) (λ _ x, x) graph_pin.
  Proof.
    iIntros "!>" (v [x|] w err Hv) "Hw"; last first.
    { change (v = None) in Hv. subst v. by iFrame. }
    destruct Hv as [Hx ->]. iDestruct "Hw" as "[Hg Hr]".
    iDestruct "Hg" as (rs) "[Hs He]". iExists (heap w), rs.
    iFrame "Hs". iSplit; first done. iIntros "Hs Hx".
    iSplitL "Hx"; first by iExists x; iFrame.
    iFrame "Hr". iExists _. by iFrame.
  Qed.

  Lemma graph_release_spec :
    ⊢ release_spec runtime (@eq (option Id)) graph_handle
      (λ _ _ before after, after = before) graph_drop.
  Proof.
    iIntros "!>" (v obj w err) "Href Hw".
    iDestruct (reference_exact with "Href") as "[-> Hx]".
    destruct obj as [x|]; last by iExists w; iFrame.
    iDestruct "Hw" as "[Hg Hr]". iDestruct "Hg" as (rs) "[Hs He]".
    iExists (heap w), rs. iFrame "Hs Hx". iIntros "Hs".
    iExists w. iSplit; first done. iFrame "Hr". iExists _. by iFrame.
  Qed.

  Lemma read_current_graph {A B} (project : object_heap Id -> A -> option B)
      a w err b (Φ : B -> iProp Σ) :
    project (heap w) a = Some b -> runtime w err -∗
    (runtime w err -∗ Φ b) -∗ run (graph_read γ project) a Φ.
  Proof.
    iIntros (Hb) "[Hg Hr] Hk". iDestruct "Hg" as (rs) "[Hs He]".
    iApply (run_graph_read γ project _ _ _ _ _ Hb with "Hs"). iIntros "Hs".
    iApply "Hk". iFrame "Hr". iExists rs. by iFrame.
  Qed.

  Lemma current_closed w err : runtime w err -∗ ⌜heap_closed (heap w)⌝.
  Proof.
    iIntros "[Hg _]". iDestruct "Hg" as (rs) "[Hs _]". by iApply (store_closed with "Hs").
  Qed.

  Lemma current_fact w err x q d :
    runtime w err -∗ object_fact γ x q d -∗ ⌜object_at (heap w) x d⌝.
  Proof.
    iIntros "[Hg _] Hd". iDestruct "Hg" as (rs) "[Hs _]". by iApply (object_lookup with "Hs Hd").
  Qed.
End Handles.
