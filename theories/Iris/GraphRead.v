From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Attributes Methods.
From SnakeEyes.Iris Require Import Contract Ownership VectorArguments ItemCalls MethodInvocation.

(* A logical read opens the authoritative graph, takes a projection,
   and restores the same authority to the continuation. The result is
   evidence about the world of this read only. *)
Section Read.
  Context `{Countable Id, !objectsG Σ Id} {A B : Type}.
  Variable γ : object_names.
  Variable project : object_heap Id -> A -> option B.

  Definition graph_read : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, (∃ h rs b, object_store γ h rs ∗ ⌜project h a = Some b⌝ ∗
      (object_store γ h rs -∗ Φ b))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (h rs b) "(Hs & %Hb & H)".
    iExists h, rs, b. iFrame. iSplit; first done.
    iIntros "Hs". by iApply "Hk"; iApply "H".
  Defined.

  Lemma run_graph_read h rs a b (Φ : B -> iProp Σ) :
    project h a = Some b -> object_store γ h rs -∗
    (object_store γ h rs -∗ Φ b) -∗ run graph_read a Φ.
  Proof. iIntros (Hb) "Hs Hk". iExists h, rs, b. by iFrame. Qed.

  Context {W E : Type}.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ heap rest).

  Lemma run_current_read a w err b (Φ : B -> iProp Σ) :
    project (heap w) a = Some b -> runtime w err -∗
    (runtime w err -∗ Φ b) -∗ run graph_read a Φ.
  Proof.
    iIntros (Hb) "Hw Hk". iDestruct "Hw" as (rs) "[Hs Hrest]".
    iApply (run_graph_read _ _ _ _ _ Hb with "Hs"). iIntros "Hs".
    iApply "Hk". iExists rs. by iFrame.
  Qed.
End Read.

Section Choices.
  Context `{Countable Id, !objectsG Σ Id} {W E : Type}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ heap rest).

  Lemma graph_choice {X K T} (left : X -> iProp Σ) (right : K -> iProp Σ)
      (select : X -> K -> W -> T) project :
    (∀ x k w, project (heap w) (x,k) = Some (select x k w)) ->
    ⊢ item_choice_spec runtime left right select (graph_read γ project).
  Proof.
    intros Hselect. iIntros "!>" (x k w) "Hx Hk Hw".
    iApply (run_current_read γ project heap rest _ _ _ _ _ (Hselect x k w) with "Hw").
    iIntros "Hw". by iFrame.
  Qed.

  Lemma graph_special {Slot} (model : method_model W Id Slot E) key project :
    (∀ x w, project (heap w) x = Some (find_special (method_attrs model) key w x)) ->
    ⊢ special_read_spec model runtime (root γ) key (graph_read γ project).
  Proof.
    intros Hproject. iIntros "!>" (x w) "Hx Hw".
    iApply (run_current_read γ project heap rest _ _ _ _ _ (Hproject x w) with "Hw").
    iIntros "Hw". by iFrame.
  Qed.
End Choices.
