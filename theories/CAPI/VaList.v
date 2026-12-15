From caesium Require Import proofmode.

(* The SysV x86-64 C parameter adjustment passes a pointer to the
   sole 24-byte va_list element. Keep pointer types distinct when a
   conversion selects the next argument, even for equal layouts. *)
Inductive pointer_kind :=
  | CString | MutableString | WideString | Object | TypeObject | VoidPtr
  | ObjectOut | CStringOut | StringOut | VoidOut | Buffer | Converter | Builder
  | IntOut (it : int_type) | LongLongOut (signed : bool).

Inductive argument :=
  | Ptr (kind : pointer_kind) (address : loc)
  | Integer (it : int_type) (number : Z)
  (* Distinct C variadic types can share a physical representation. *)
  | LongLong (signed : bool) (number : Z).

Definition representable (arg : argument) : Prop :=
  match arg with
  | Ptr _ _ => True
  | Integer it n => n ∈ it
  | LongLong signed n => n ∈ (if signed then i64 else u64)
  end.

Definition cursor_layout := Layout 24 3.

(* The projection relates the physical cursor to its remaining typed
   arguments and owns the required register-save and overflow storage.
   Pointees (for instance the bytes behind a CString argument) are
   borrowed separately by the particular API. None represents a
   cursor usable only for va_end, distinct from Some []. *)
Definition projection (Σ : gFunctors) :=
  loc -> val -> option (list argument) -> iProp Σ.

Section Cursor.
  Context `{!refinedcG Σ}.
  Variable project : projection Σ.

  Definition cursor (p : loc) (state : option (list argument)) : iProp Σ :=
    (∃ v, ⌜p.2 ≠ 0 ∧ has_layout_loc p cursor_layout ∧ has_layout_val v cursor_layout⌝ ∗
       p ↦ v ∗ project p v state)%I.

  Definition active p args : iProp Σ :=
    (⌜Forall representable args⌝ ∗ cursor p (Some args))%I.
  Definition spent p := cursor p None.

  Lemma cursor_open p state :
    cursor p state -∗
    ∃ v, ⌜p.2 ≠ 0 ∧ has_layout_loc p cursor_layout ∧ has_layout_val v cursor_layout⌝ ∗
      p ↦ v ∗ (p ↦ v -∗ cursor p state).
  Proof.
    iIntros "H". iDestruct "H" as (v Hv) "[Hp Hproject]".
    iExists v. iFrame. iSplit; first done. iIntros "Hp". iExists v. by iFrame.
  Qed.

  Lemma active_address p args :
    active p args -∗ ⌜p.2 ≠ 0 ∧ has_layout_loc p cursor_layout⌝.
  Proof. iIntros "[_ H]". iDestruct "H" as (v (Hp & Halign & _)) "_". done. Qed.
End Cursor.
