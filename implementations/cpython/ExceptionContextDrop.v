From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedGraph RegisteredContext ContextField.
From SnakeEyes.CAPI Require Import Unary HandleTable HandleDrop ContextField.
From SnakeEyes.CPython Require Import ReferenceWrappers ReferenceCounts CountWord Immortal Decrement
  ReleaseCounts DropContinuation ExceptionContextState ExceptionSlotDrop.

Section Release.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation ptr := (address tab).
  Local Notation get := (Iris.ContextField.context site m).
  Local Notation graph w := (ContextEdge.heap site (get w)).
  Local Notation physical := (context_physical site m tab outside).
  Local Notation current := (ContextField.state γ η site m physical).
  Local Notation count := (external_count (λ _, outside)).
  Local Notation held := (accepted_ref (root γ)).

  (* A zero-count callback receives the committed field, the exact
     root ledger after the decrement and the count words of every
     other live object. It has access to the updated record. *)
  Definition context_dying x w rs err :=
    (⌜live (graph w) x⌝ ∗ ⌜x ∉ with_indicator rs err⌝ ∗ ⌜count (graph w) x = 0%nat⌝ ∗
     storage γ η site get w rs err ∗ context_slot site tab (get w) ∗
     other_counts ptr (λ _, outside) (graph w) (with_indicator rs err) x ∗
     full_count (ptr x) 0 1)%I.

  Definition context_final (dealloc : loc) value w rs err (Q : iProp Σ) : iProp Σ :=
    match value with
    | Some x => context_dying x w rs err -∗ WP call_ptr dealloc (ptr x) {{ _, Q }}
    | None => emp
    end%I.

  Lemma wp_context_drop xdec dealloc w rs err value raw (Q : iProp Σ) :
    val_to_loc raw = Some (location tab value) ->
    xdecref_entries xdec dealloc -∗ held value -∗ current w (register rs value) err -∗
    (context_final dealloc value w rs err Q ∧ (current w rs err -∗ Q)) -∗
    WP Call (Val xdec) [Val raw] {{ _, Q }}.
  Proof.
    apply (wp_slot_drop γ η site m (Link ContextLink) tab outside
      (λ u, context_slot site tab (get u))).
  Qed.
End Release.
