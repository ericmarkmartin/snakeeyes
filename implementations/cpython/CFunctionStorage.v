From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result MethodDef CFunctions.
From SnakeEyes.CAPI Require Import Unary Reference MethodDef.
From SnakeEyes.CPython Require Import Fields SizeDispatch CFunctionCode CFunctionNewCode
  CFunctionFrame.

Local Open Scope string_scope.

Lemma method_object_layouts :
  CFunctionNewCode.struct_methoddef = CFunctionCode.struct_methoddef /\
  CFunctionNewCode.struct_cfunction = CFunctionCode.struct_cfunction /\
  ly_size struct_cfunction = 56%nat /\ ly_size struct_cmethod = 64%nat /\
  offset_of (sl_members struct_cfunction) "m_module" = Some 32%nat /\
  offset_of (sl_members struct_cfunction) "m_weakreflist" = Some 40%nat /\
  offset_of (sl_members struct_cfunction) "vectorcall" = Some 48%nat /\
  offset_of (sl_members struct_cmethod) "mm_class" = Some 56%nat.
Proof. split; first by apply struct_layout_eq. split; first by apply struct_layout_eq. done. Qed.

Definition method_check {O Fn} (b : builtin O Fn) := check_method (definition b) (defining_class b).

Definition build_method {W O Fn E} (m : function_model W O Fn E) (b : builtin O Fn) :=
  create m (definition b) (stored_self b) (module_value b) (defining_class b).

Section Storage.
  Context `{!refinedcG Σ}.

  Definition blank_fields p : iProp Σ :=
    (loc_in_bounds p 56 ∗ (p +ₗ 16) ↦|void*| ∗ (p +ₗ 24) ↦|void*| ∗
      (p +ₗ 32) ↦|void*| ∗ (p +ₗ 40) ↦|void*| ∗ (p +ₗ 48) ↦|void*|)%I.

  Definition filled_fields e c p a : iProp Σ :=
    (loc_in_bounds p 56 ∗ temporary (p +ₗ 16) (Some (arg_def a)) ∗
      temporary (p +ₗ 24) (Some (arg_self a)) ∗ temporary (p +ₗ 32) (Some (arg_module a)) ∗
      temporary (p +ₗ 40) (Some NULL_loc) ∗ temporary (p +ₗ 48) (Some (vector_entry e c)))%I.

  Definition class_field c p cls : iProp Σ :=
    if c is DefiningClass then (loc_in_bounds p 64 ∗ temporary (p +ₗ 56) cls)%I else True%I.

  Definition fresh_method e c (p : loc) : iProp Σ :=
    (⌜p.2 ≠ 0⌝ ∗ object_type p (allocation_type e c) ∗ blank_fields p ∗ class_field c p None)%I.

  Definition initialized_method e c (p : loc) a : iProp Σ :=
    (⌜p.2 ≠ 0⌝ ∗ object_type p (allocation_type e c) ∗ filled_fields e c p a ∗
      class_field c p (Some (arg_class a)))%I.

  Context {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver edge : loc -> O -> iProp Σ.
  Variable untracked tracked : W -> convention -> loc -> iProp Σ.
  Implicit Types (a : method_args) (b : builtin O Fn).

  Definition method_inputs (ref : loc -> O -> iProp Σ) a b : iProp Σ :=
    (live_argument ref (arg_self a) (stored_self b) ∗
     live_argument ref (arg_module a) (module_value b) ∗
     live_argument ref (arg_class a) (defining_class b))%I.

  (* The allocator initializes the header and owns the GC prefix. The
     constructor takes exclusive ownership of every uninitialized field. *)
  Definition new_storage_once e b c w : iProp Σ :=
    (WP call_ptr (gc_new e) (allocation_type e c) {{ v,
        (⌜v = val_of_loc NULL_loc⌝ ∗ ∃ err after,
          ⌜allocate m b c w (Raised err) after⌝ ∗ runtime after (Some err)) ∨
        (∃ p, ⌜v = val_of_loc p⌝ ∗ untracked w c p ∗ fresh_method e c p ∗ runtime w None) }})%I.

  Definition new_storage e : iProp Σ :=
    (□ ∀ b c w, ⌜method_check b = Accepted c⌝ -∗ runtime w None -∗
      new_storage_once e b c w)%I.

  Definition track_storage e : iProp Σ :=
    (□ ∀ w c p, untracked w c p -∗ runtime w None -∗
      WP call_ptr (gc_track e) p {{ _, tracked w c p ∗ runtime w None }})%I.

  Definition constructor_error b w : iProp Σ :=
    (∃ err after, ⌜build_method m b w (Raised err) after⌝ ∗ runtime after (Some err))%I.

  (* The physical postcondition exposes each retained reference and each
     stored pointer. A heap interpretation can now install the object. *)
  Definition constructor_result e a b w v : iProp Σ :=
    (method_inputs receiver a b ∗
      ((⌜v = val_of_loc NULL_loc⌝ ∗ constructor_error b w) ∨
       (∃ p c, ⌜v = val_of_loc p ∧ method_check b = Accepted c⌝ ∗
         initialized_method e c p a ∗ tracked w c p ∗ method_inputs edge a b ∗ runtime w None)))%I.

  Lemma allocation_error b c w err after :
    method_check b = Accepted c -> allocate m b c w (Raised err) after ->
    runtime after (Some err) -∗ constructor_error b w.
  Proof.
    destruct b as [d self module cls]. iIntros (Hcheck Halloc) "Hw".
    iExists err, after. iFrame. iPureIntro. rewrite /method_check /= in Hcheck.
    by rewrite /build_method /create /= Hcheck.
  Qed.
End Storage.
