From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre lifting adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Size.
From SnakeEyes.Palladium Require Import Language Execution ReturnObject FrameLink FrameEmbedding FrameTransfer
  Binding Resources Typing ReturnResources ReturnTyping.

Section Frames.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state (result_world W Id) Id),
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ ε : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation env := (environment Σ W Id).
  Local Notation final := (returns γ ε heap extra).
  Implicit Types (Γ : env) (P : W -> api_result Id Id -> iProp Σ)
    (Q : postcondition Σ W Id).

  (* The success continuation may choose a refinement after learning
     the returned identity and seeing the callee's final resources.
     There is one root for this identity. The caller receives it as
     its only local. On propagation no continuation proof is needed. *)
  Definition caller_ready next Q w y :=
    (∃ Δ : env, ⌜names Δ = [y]⌝ ∗ ⌜typed m γ ε heap extra Δ next Q⌝ ∗
      core w None ∗ evidence Δ w)%I.

  Definition linked_typed Γ body next Q :=
    Γ ≠ [] ∧ ∃ P,
      object_typed m γ δ heap extra Γ [] body P ∧
      (∀ w y, core w None -∗ P w (Returned y) -∗ caller_ready next Q w y) ∧
      (∀ w e, P w (Raised e) -∗ Q w (Raised e)).

  Context `{!invGS Σ, !ghost_varG Σ bool}.

  Theorem linked_typed_sound π Γ body next Q w :
    linked_typed Γ body next Q ->
    phase π false -∗ ghost_var ε 1 (w,(None : option Id)) -∗
    list_roots γ (names Γ) -∗ evidence Γ w -∗
    machine_token δ ((w,None),None) -∗ core w None -∗
    linked_wp m π δ ε (Callee (Running (names Γ) body) next)
      (λ out, phase π true ∗ final Q out)%I.
  Proof.
    iIntros ([Hne [P [Hcallee [Hnext Herror]]]]) "Hg Hnew Hroots Henv Ht Hw".
    iPoseProof (object_wp m γ δ heap extra Γ [] body P w Hne Hcallee
      with "Hroots Henv Ht Hw") as "Hwp".
    iApply (compose_frames m π δ ε _ next
      (λ after r, core after (pending_error r) ∗ caller_owns γ r ∗ P after r)%I
      (final Q) with "Hg Hnew Hwp").
    iIntros (after [y|e]) "(Hw & Hr & HP) Ht".
    - iDestruct (Hnext with "Hw HP") as (Δ Hnames Htyped) "[Hw Henv]".
      rewrite /start_caller -Hnames.
      iApply (typed_sound _ _ _ _ _ _ _ _ Htyped after).
      rewrite /frame Hnames /list_roots big_sepL_singleton. by iFrame.
    - iApply (program_finished m ε). iExists after. iFrame "Ht Hw".
      by iApply Herror.
  Qed.
End Frames.
