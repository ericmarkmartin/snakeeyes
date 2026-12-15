From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed StructSequence.
From SnakeEyes.Iris Require Import Contract StructSequence.
From SnakeEyes.CAPI Require Import Unary Indexed Ternary Forward Ssize Reference Binding ObjectCall
  TypeSpec CString.
Require SnakeEyes.CAPI.Memory.

Section Description.
  Context `{!refinedcG Σ}.
  Variable unnamed : loc.
  (* The caller can recover the descriptor and array after the call.
     Member names and docs may also be used by long-lived descriptors. *)
  Variable permanent : loc -> list Z -> Prop.

  Definition stable_name (p : loc) bytes :=
    (⌜permanent p bytes⌝ ∗ ∃ q : Qp, ⌜(q < 1)%Qp⌝ ∗ cstring_fraction p q bytes)%I.

  Definition optional_doc p doc : iProp Σ :=
    match doc with None => ⌜p = NULL_loc⌝%I | Some bytes => stable_name p bytes end.

  Definition field_name p name : iProp Σ :=
    match name with
    | None => ⌜p = unnamed ∧ unnamed.2 ≠ 0⌝%I
    | Some bytes => (⌜p.2 ≠ unnamed.2⌝ ∗ stable_name p bytes)%I
    end.

  Fixpoint field_array (p : loc) (fs : list member) : iProp Σ :=
    (loc_in_bounds p 16 ∗
     match fs with
     | [] => pointer_field p NULL_loc
     | f :: tail => ∃ name doc,
         pointer_field p name ∗ field_name name (member_name f) ∗
         pointer_field (p +ₗ 8) doc ∗ optional_doc doc (member_doc f) ∗
         field_array (p +ₗ 16) tail
     end)%I.

  Definition description_memory (p : loc) d :=
    (∃ name doc table,
      ⌜p.2 ≠ 0 ∧ table.2 ≠ 0 ∧ 24 + 8 * Z.of_nat (invisible d) <= max_int i32 ∧
          Z.of_nat (arity d) <= max_int i32⌝ ∗ loc_in_bounds p 32 ∗
      pointer_field p name ∗ stable_name name (qualified d) ∗
      pointer_field (p +ₗ 8) doc ∗ optional_doc doc (documentation d) ∗
      pointer_field (p +ₗ 16) table ∗ field_array table (fields d) ∗
      integer_field (p +ₗ 24) i32 (Z.of_nat (visible d)))%I.
End Description.

Section Bindings.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : row_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable access : bool -> loc -> O -> description -> list (option O) -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition type_api unnamed permanent (api : loc) :=
    type_spec m runtime (description_memory unnamed permanent) (object_binding owned (call_ptr api)).

  Definition new_api (api : loc) :=
    new_spec m runtime receiver NULL_loc access (Memory.pointer_result (call_ptr api)).

  Definition get_binding (api : loc) :=
    projected_binding (Σ:=Σ) (λ a : loc * val, call_index api a.1 a.2) id.

  Definition fill_binding (api : loc) :=
    projected_binding (Σ:=Σ) (λ a : loc * val * loc, call_three api a.1.1 a.1.2 a.2) (λ _, tt).

  Definition get_api (api : loc) :=
    get_spec runtime index_value (borrowed live address) access (get_binding api).

  Definition fill_api (api : loc) :=
    fill_spec m runtime owned index_value access (fill_binding api).
End Bindings.
