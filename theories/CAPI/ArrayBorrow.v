From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.Iris Require Import Contract Reference Ownership GraphHandles Array.
From SnakeEyes.CAPI Require Import Reference Ssize Indexed Array HandleTable HandleDrop RootPointer.

Section Access.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {W E : Type}.
  Variable γ : object_names.
  Variable tab : table Id.
  Variable entry : binding Σ (Id * Z) (option Id).
  Local Notation ptr := (address tab).
  Local Notation handle := (graph_handle γ).
  Local Notation recv := (at_pointer tab (root γ)).
  Local Notation same := (@eq (option Id)).
  Local Notation addr := (λ _ : W, @id Id).

  (* The callee returns a borrowed location or null. Turning it into an
     additional root requires a separate promotion step. *)
  Definition borrows (fn : loc) : iProp Σ :=
    (□ ∀ x i n Φ, ⌜index_value i n⌝ -∗ run entry (x,n) Φ -∗
      WP call_index fn (ptr x) i {{ v, ∃ y, ⌜val_to_loc v = Some (location tab y)⌝ ∗ Φ y }})%I.

  Variable model : array_model W Id E.
  Variable state : W -> option E -> iProp Σ.
  Variable live : W -> Id -> Prop.
  Variable owned : loc -> Id -> iProp Σ.

  Theorem borrow_api access fn :
    strong_access access = false ->
    Iris.Array.read_spec model state handle handle (@eq Z) same live addr (family access) false
      entry -∗ borrows fn -∗
    array_read_spec model state recv owned live (λ _, ptr) access fn.
  Proof.
    intros Hborrow. iIntros "#Hapi #Hfn !>" (p i items x w n Hi Hitems) "[-> Hx] Hw".
    iPoseProof ("Hapi" $! x n items x w n with "[//] [//] [Hx] Hw") as "H"; first by iFrame.
    iPoseProof ("Hfn" $! x i n _ with "[//] H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (y Hy) "[[_ Hx] H]".
    iSplitL "Hx"; first by iFrame.
    iDestruct "H" as (out after Hread) "[[%Hb _] Hw]".
    iExists out, after. iSplit; first done.
    destruct out as [z|e].
    - destruct Hb as [Hlive ->]. iFrame "Hw". iSplit.
      + iPureIntro. split; first done. split; [done|apply nonnull].
      + by destruct access.
    - change (y = None) in Hb. subst y. iFrame "Hw". iSplit; first done. by destruct access.
  Qed.
End Access.
