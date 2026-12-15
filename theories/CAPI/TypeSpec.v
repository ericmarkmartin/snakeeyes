From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result TypeInfo TypeSpec.
From SnakeEyes.Iris Require Import Contract TypeSpec.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Reference CString Status
  Binding ObjectCall TypeInfo.

Definition create_call how (api : loc) (h : arguments loc loc) : expr :=
  match how with
  | FromSpec => call_ptr api (declaration_arg h)
  | WithBases => call_pair api (declaration_arg h) (bases_arg h)
  | FromModule => call_three api (module_arg h) (val_of_loc (declaration_arg h)) (bases_arg h)
  | FromMeta => Call (Val api) [Val (meta_arg h); Val (module_arg h);
                                Val (declaration_arg h); Val (bases_arg h)]
  end.

Section Description.
  Context `{!refinedcG Σ}.

  Definition integer_field (p : loc) it n : iProp Σ :=
    (⌜has_layout_loc p (it_layout it)⌝ ∗ ∃ v, ⌜val_to_Z v it = Some n⌝ ∗ p ↦ v)%I.

  Definition pointer_field (p q : loc) : iProp Σ :=
    (⌜has_layout_loc p void*⌝ ∗ p ↦ val_of_loc q)%I.

  Definition slot_function (p : loc) (value : option loc) : iProp Σ :=
    (⌜match value with Some q => q.2 <> 0 | None => True end⌝ ∗
      pointer_field (p +ₗ 8) (default NULL_loc value))%I.

  (* The terminator's value field is never read. No permission is
     required for the padding between the index and pointer. *)
  Fixpoint slot_array (p : loc) (es : list (Z * option loc)) : iProp Σ :=
    (loc_in_bounds p 16 ∗
      match es with
      | [] => integer_field p i32 0
      | (index, value) :: rest =>
          ⌜index ≠ 0⌝ ∗ integer_field p i32 index ∗ slot_function p value ∗
          slot_array (p +ₗ 16) rest
      end)%I.

  Definition spec_fields (p name table : loc) (spec : declaration loc) : iProp Σ :=
    (loc_in_bounds p 32 ∗ ⌜p.2 ≠ 0 ∧ table.2 ≠ 0⌝ ∗
      pointer_field p name ∗ cstring name (type_name spec) ∗
      integer_field (p +ₗ 8) i32 (basic spec) ∗ integer_field (p +ₗ 12) i32 (item spec) ∗
      integer_field (p +ₗ 16) u32 (initial_flags spec) ∗ pointer_field (p +ₗ 24) table)%I.

  Variable payloads : declaration loc -> iProp Σ.

  Definition spec_memory (p : loc) spec : iProp Σ :=
    (∃ name table, spec_fields p name table spec ∗ slot_array table (entries spec) ∗
       payloads spec)%I.
End Description.

Section Types.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : creation_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned raw : loc -> O -> iProp Σ.
  Variable payloads : declaration loc -> iProp Σ.

  Definition construct_api how api :=
    construction_spec model final_slot type_alignment runtime (live_argument receiver)
      (spec_memory payloads) how (object_binding owned (create_call how api)).

  Definition ready_api api :=
    ready_spec model runtime raw (int_binding status_code (call_ptr api)).

  Definition simple_request (spec : declaration loc) : request O loc :=
    Inputs None None spec None.

  Lemma wp_from_spec api spec p w :
    admissible model w (simple_request spec) ->
    construct_api FromSpec api -∗ spec_memory payloads p spec -∗ runtime w None -∗
    WP call_ptr api p {{ v, spec_memory payloads p spec ∗ object_post runtime owned
      (create model final_slot type_alignment FromSpec (simple_request spec) w) v }}.
  Proof.
    iIntros (Hok) "#Hapi Hmem Hw".
    iPoseProof ("Hapi" $! (Inputs NULL_loc NULL_loc p NULL_loc) (simple_request spec) w
      with "[] [Hmem] Hw") as "H".
    { done. }
    { rewrite /inputs /simple_request /live_argument /=. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hstep) "[Hin Hw]".
    iDestruct "Hin" as "(_ & _ & $ & _)". iExists out, after. iSplit; first done.
    destruct out; by iFrame.
  Qed.
End Types.
