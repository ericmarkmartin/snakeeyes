From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception.
From SnakeEyes.Iris Require Import Contract Reference Ownership Loan GraphRead Size
  Indicator Realization GraphHandles.

(* An independent ghost variable selects the current exception. Roots
   alone cannot distinguish an indicator from an ordinary caller-owned
   reference to the same object. *)
Section Indicator.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation slot := (ghost_var η 1 (A := option Id)).
  Local Notation held := (indicator_root γ (@id Id)).

  Definition graph_swap : binding Σ (option Id) (option Id).
  Proof.
    refine {| run := λ next Φ, (∃ old, slot old ∗ held old ∗ held next ∗
      (slot next -∗ held next -∗ held old -∗ Φ old))%I |}.
    iIntros (next Φ Ψ) "H Hk". iDestruct "H" as (old) "(Hv & Hx & Hy & H)".
    iExists old. iFrame. iIntros "Hv Hy Hx". iApply "Hk". by iApply ("H" with "Hv Hy Hx").
  Defined.

  Lemma realize_swap : realizable graph_swap.
  Proof.
    iIntros (next Φ) "H". iDestruct "H" as (old) "(Hv & Hx & Hy & Hk)".
    iMod (ghost_var_update next with "Hv") as "Hv". iModIntro.
    iExists old. by iApply ("Hk" with "Hv Hy Hx").
  Qed.

  Definition graph_replace := loan_binding graph_swap (graph_drop γ).

  Lemma realize_replace : realizable graph_replace.
  Proof. apply realize_loan; [apply realize_swap|apply realize_drop]. Qed.

  Definition pass_absent {B} (entry : binding Σ (option Id) B) : binding Σ unit B.
  Proof.
    refine {| run := λ _ Φ, run entry None Φ |}.
    iIntros (_ Φ Ψ) "H Hk". by iApply (run_wand with "H Hk").
  Defined.

  Definition graph_take := pass_absent graph_swap.
  Definition graph_clear := pass_absent graph_replace.

  Lemma realize_take : realizable graph_take.
  Proof. intros [] Φ. apply (realize_swap None). Qed.

  Lemma realize_clear : realizable graph_clear.
  Proof. intros [] Φ. apply (realize_replace None). Qed.

  (* Raising a known live exception acquires a fresh root before
     replacing the old one, even if the two identities coincide. *)
  Definition graph_raise := loan_binding (graph_pin γ) graph_replace.

  Lemma realize_raise : realizable graph_raise.
  Proof. apply realize_loan; [apply realize_pin|apply realize_replace]. Qed.

  Definition graph_probe : binding Σ unit (option Id).
  Proof.
    refine {| run := λ _ Φ, (∃ err, slot err ∗ (slot err -∗ Φ err))%I |}.
    iIntros (_ Φ Ψ) "H Hk". iDestruct "H" as (err) "[Hv H]".
    iExists err. iFrame. iIntros "Hv". by iApply "Hk"; iApply "H".
  Defined.

  Lemma realize_probe : realizable graph_probe.
  Proof.
    iIntros ([] Φ) "H". iDestruct "H" as (err) "[Hv H]".
    iModIntro. iExists err. by iApply "H".
  Qed.

  (* [occurred_spec] uses a total class projection. The implementation
     requires a live object and never consults the default branch. *)
  Definition pending_class (h : object_heap Id) x :=
    match h !! x with Some (Some d) => class_id d | _ => x end.

  Definition probe_class (h : object_heap Id) err :=
    match err with
    | Some x => match h !! x with
      | Some (Some d) => Some (Some (class_id d))
      | _ => None
      end
    | None => Some None
    end.

  Definition graph_occurred := loan_binding graph_probe (graph_read γ probe_class).

  Lemma realize_occurred : realizable graph_occurred.
  Proof. apply realize_loan; [apply realize_probe|apply realize_read]. Qed.

  Context {W : Type}.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Definition indicator_state (w : W) err := (slot err ∗ extra w)%I.
  Definition indicator_runtime := graph_runtime heap γ id indicator_state.
  Local Notation runtime := indicator_runtime.

  Lemma graph_swap_spec w old next v :
    graph_reference γ next v -∗ runtime w old -∗
    run graph_swap v (λ r, graph_reference γ old r ∗ runtime w next)%I.
  Proof.
    iIntros "Hnew [Hg [Hv Hr]]". iDestruct (reference_exact with "Hnew") as "[-> Hnew]".
    iDestruct "Hg" as (rs) "[Hs Hold]". iExists old. iFrame "Hv Hold Hnew".
    iIntros "Hv Hnew Hold". rewrite reference_exact. iFrame.
    done.
  Qed.

  Lemma graph_take_spec :
    ⊢ take_spec runtime (graph_reference γ) graph_take.
  Proof.
    iIntros "!>" (w err) "Hw". by iApply (graph_swap_spec w err None None with "[] Hw").
  Qed.

  Lemma graph_replace_spec :
    ⊢ replace_spec runtime (graph_reference γ)
      (λ _ _ before after, after = before) graph_replace.
  Proof.
    iIntros "!>" (w old next v) "Hnext Hw".
    iPoseProof (graph_swap_spec w old next v with "Hnext Hw") as "H".
    iApply (run_wand graph_swap with "H").
    iIntros (r) "[Hr Hw]".
    iPoseProof (graph_release_spec γ heap indicator_state) as "#Hdrop".
    iPoseProof ("Hdrop" $! r old w next with "Hr Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "H". iDestruct "H" as (after Hstep) "Hw".
    iExists after. iFrame. by destruct old.
  Qed.

  Lemma graph_clear_spec :
    ⊢ clear_spec runtime (λ _ before after, after = before) graph_clear.
  Proof.
    iPoseProof graph_replace_spec as "#Hreplace".
    iIntros "!>" (w err) "Hw". by iApply ("Hreplace" $! w err None None with "[] Hw").
  Qed.
  Lemma graph_raise_spec w err x :
    live (heap w) x -> runtime w err -∗
    run graph_raise (Some x) (λ _, runtime w (Some x)).
  Proof.
    iIntros (Hx) "Hw".
    iPoseProof (graph_promote_spec γ heap indicator_state) as "#Hpin".
    iPoseProof ("Hpin" $! (Some x) (Some x) w err with "[] Hw") as "H"; first done.
    iApply (run_wand (graph_pin γ) with "H"). iIntros (v) "[Hx Hw]".
    iPoseProof graph_replace_spec as "#Hput".
    iPoseProof ("Hput" $! w err (Some x) v with "Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "H".
    iDestruct "H" as (after Hafter) "Hw". by destruct err; simpl in Hafter; subst.
  Qed.

  Lemma graph_probe_spec w err :
    runtime w err -∗ run graph_probe tt (λ actual, ⌜actual = err⌝ ∗ runtime w err)%I.
  Proof.
    iIntros "[Hg [Hv Hr]]". iExists err. iFrame "Hv". iIntros "Hv". by iFrame.
  Qed.

  Lemma graph_occurred_spec :
    ⊢ occurred_spec runtime (λ w, pending_class (heap w)) (@eq (option Id)) graph_occurred.
  Proof.
    iIntros "!>" (w err) "Hw".
    iPoseProof (graph_probe_spec w err with "Hw") as "H".
    iApply (run_wand graph_probe with "H"). iIntros (actual) "[-> Hw]".
    iAssert ⌜probe_class (heap w) err = Some (option_map (pending_class (heap w)) err)⌝%I as %Hr.
    { destruct err as [x|]; last done. iDestruct "Hw" as "[Hg _]".
      iDestruct (pending_live with "Hg") as %(d & Hd). by rewrite /probe_class /= /pending_class Hd. }
    iApply (read_current_graph γ heap indicator_state probe_class _ _ _ _ _ Hr with "Hw").
    iIntros "Hw". by iFrame.
  Qed.
End Indicator.
