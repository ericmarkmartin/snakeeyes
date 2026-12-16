From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Contract Ownership OptionalObject Indicator GraphRead
  GraphHandles GraphRoots GraphIndicator CountedGraph.

Definition present_test {Σ : gFunctors} {O : Type} (value : option O) flag : iProp Σ :=
  ⌜present value = flag⌝%I.

Section Probe.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Context {W : Type}.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable rs : gmultiset Id.
  Local Notation state := (λ w, counted_state γ ρ heap extra w rs).
  Local Notation kind := (λ w, pending_class (heap w)).
  Local Notation probe := (graph_occurred γ ρ).

  (* Do not existentially hide the roots at the first observation.
     The indicator and its occurrence in the multiset are preserved
     together with the caller's exact remaining count. *)
  Theorem counted_occurred :
    ⊢ occurred_spec state kind (@eq (option Id)) probe.
  Proof.
    iIntros "!>" (w [e|]) "(Hs & He & Hx)".
    - iAssert ⌜live (heap w) e⌝%I as %(d & Hd).
      { iDestruct "He" as "[_ Hr]". by iApply (root_live with "Hs Hr"). }
      iApply (run_probe_installed γ ρ _ _ _ _ _ Hd with "Hs He").
      iIntros "Hs He". iFrame "Hs He Hx". iPureIntro.
      unfold observed, pending_class. by rewrite /= Hd.
    - iDestruct "He" as "[Hv Hr]".
      iExists None. iFrame "Hv". iIntros "Hv".
      iApply (run_graph_read γ probe_class (heap w) _ None None _ eq_refl with "Hs").
      iIntros "Hs". by iFrame.
  Qed.

  Lemma counted_test :
    ⊢ indicator_spec state present_test probe.
  Proof.
    iPoseProof counted_occurred as "#H".
    iIntros "!>" (w err) "Hw".
    iApply (run_wand with "(H Hw)"). iIntros (p) "[%Hp $]".
    iPureIntro. unfold observed in Hp. subst p. by destruct err.
  Qed.

  Lemma test_reference :
    ⊢ test_spec (@eq (option Id)) (graph_handle γ) present_test.
  Proof.
    iIntros "!>" (obj v) "Hv". iSplit; last done.
    iDestruct (reference_exact γ obj v with "Hv") as "[-> _]". done.
  Qed.
End Probe.
