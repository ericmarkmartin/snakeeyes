From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ContextEdge ExceptionFields CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership Tracing GraphHandles GraphTransition
  OperatorPhase RegisteredAlias RegisteredContext Realization StorageRead Loan ExceptionFields.
Require SnakeEyes.Iris.ExceptionSlot.

(* Focus on one writable field, with another field accounted for in
   the same receiver record. This avoids needing two full permissions
   for the receiver. An alias contributes a separate edge occurrence. *)
Section Baseline.
  Context `{Countable Id}.
  Variable site : context_site Id.
  Local Notation src := (owner site).

  Definition supports (v : option Id) :=
    match v with Some x => x ∈ extra_edges (baseline site) | None => True end.

  Lemma available_in slot v :
    supports v -> heap_closed (heap site slot) -> available (heap site slot) v.
  Proof.
    destruct v as [x|]; last done. intros Hedge Hclosed.
    apply (proj1 (Hclosed _ _ (present site slot))). right. right. left.
    destruct slot; last done. by right.
  Qed.

  Context {W : Type} `{!objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable field other : W -> option Id.
  Local Notation state := (storage γ η site field).
  Local Notation held := (accepted_ref (root γ)).
  Definition indexed w (i : gmultiset Id * option Id) := state w i.1 i.2.
  Definition lookup w (p : Id) :=
    if bool_decide (p = src) then Some (other w) else None.
  Definition read := loan_binding (storage_read indexed lookup) (graph_pin γ).

  Theorem run_read w rs err :
    supports (other w) ->
    state w rs err -∗ run read src (λ v,⌜v = other w⌝ ∗ held v ∗
      state w (register rs v) err)%I.
  Proof.
    iIntros (Hsupport) "Hw".
    iApply (run_storage_read indexed lookup w (rs,err) src (other w) with "Hw").
    { by rewrite /lookup bool_decide_true. }
    iIntros "[Hw Hd]". iAssert (⌜heap_closed (heap site (field w))⌝)%I as %Hclosed.
    { iDestruct "Hw" as "[Hs _]". by iDestruct (trace_valid with "Hs") as %[? _]. }
    iPoseProof (pin γ _ η w rs err (other w) (available_in _ _ Hsupport Hclosed)
      with "Hw") as "H".
    iApply (run_wand (graph_pin γ) with "H"). iIntros (v) "(-> & Hx & Hw)". by iFrame.
  Qed.

  Lemma realize_read : realizable read.
  Proof. apply realize_loan; [apply realize_storage_read|apply realize_pin]. Qed.
End Baseline.

Section Api.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable primary source : Runtime.ExceptionFields.field.
  Local Notation value := (ExceptionSlot.value site m).
  Local Notation reader := (read site γ η (value primary) (value source)).

  Theorem get_ok :
    ExceptionSlot.identifies site m ->
    (∀ w,supports site (value source w)) ->
    ⊢ getter_spec m (ExceptionSlot.visible γ η site m primary)
      (ExceptionSlot.receiver γ site) (ExceptionSlot.reference γ) source reader.
  Proof.
    intros Hid Hsupport. iIntros "!>" (p x e w err Hx) "[%Hp Hr] H".
    destruct Hp as [-> ->]. specialize (Hid w e Hx). subst e.
    iDestruct "H" as (rs) "Hw".
    iPoseProof (run_read site γ η (value primary) (value source) w rs err
      (Hsupport w) with "Hw") as "H".
    iApply (run_wand reader with "H"). iIntros (v) "(-> & Hx & Hw)".
    iSplitL "Hr"; first by iFrame. iSplitL "Hx"; first by iFrame. by iExists _.
  Qed.
End Api.
