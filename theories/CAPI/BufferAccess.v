From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BufferLayout BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract BufferAccess.
From SnakeEyes.CAPI Require Import Unary Reference Binding Status Ssize BufferLayout.
Require SnakeEyes.CAPI.TypeSpec.

Definition get_call (api : loc) (arg : loc * loc * val) : expr :=
  let '(h,p,v) := arg in Call (Val api) [Val h; Val p; Val v].
Definition fill_info_call (api : loc) (arg : loc * loc * loc * val * val * val) : expr :=
  let '(p,h,q,n,ro,v) := arg in Call (Val api) [Val p; Val h; Val q; Val n; Val ro; Val v].

(* Failures and releases make descriptor storage available again. Only
   release guarantees a null owner cell. Other fields may dangle. *)
Section Slots.
  Context `{!refinedcG Σ}.

  Definition view_layout := Layout 80 3.
  Definition view_space (p : loc) := (p ↦|view_layout|)%I.
  Definition cleared_view (p : loc) : iProp Σ :=
    (∃ v, ⌜has_layout_val v view_layout ∧ has_layout_loc p view_layout ∧
           val_to_loc (take 8 (drop 8 v)) = Some NULL_loc⌝ ∗ p ↦ v)%I.

  Lemma reuse_view p : cleared_view p -∗ view_space p.
  Proof. iIntros "H". iDestruct "H" as (v (Hv & Hp & _)) "H". iExists v. by iFrame. Qed.
End Slots.

Section Views.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.

  (* The exporter supplies the remaining five fields and any private
     release permissions. Metadata can be shared by multiple exports. *)
  Definition view_fields (p : loc) (i : issued T O B) : iProp Σ :=
    let b := contents i in let g := BufferAccess.layout b in
    (loc_in_bounds p 80 ∗ number (p +ₗ 16) (byte_count g) ∗
      ⌜(address (provider i)).2 ≠ 0⌝ ∗ pointer_cell (p +ₗ 8) (address (provider i)) ∗
      pointer_cell p (start (base_id b)) ∗ number (p +ₗ 24) (item_bytes g) ∗
      TypeSpec.integer_field (p +ₗ 32) i32 (bool_to_Z (readonly b)) ∗
      TypeSpec.integer_field (p +ₗ 36) i32 (Z.of_nat (dimensions g)) ∗ auxiliary p i)%I.

  Definition acquire_api (api : loc) :=
    acquire_spec m runtime receiver int_value view_space view_fields ticket
      (int_binding (λ _, 0) (get_call api)).

  Definition release_api (api : loc) :=
    release_spec m runtime cleared_view view_fields ticket (projected_binding (call_ptr api) (λ _, tt)).

  Variable format : loc -> list Z -> iProp Σ.

  Definition format_field (p : loc) (value : option (list Z)) : iProp Σ :=
    match value with
    | None => pointer_cell p NULL_loc
    | Some data => (∃ ptr, ⌜ptr.2 ≠ 0⌝ ∗ pointer_cell p ptr ∗ format ptr data)%I
    end.

  Definition initialized (p h : loc) (obj : option O) (b : buffer B) : iProp Σ :=
    (geometry_fields p (start (base_id b)) (BufferAccess.layout b) ∗
     pointer_cell (p +ₗ 8) h ∗ live_argument owned h obj ∗
     TypeSpec.integer_field (p +ₗ 32) i32 (bool_to_Z (readonly b)) ∗
     format_field (p +ₗ 40) (format_bytes b) ∗ pointer_cell (p +ₗ 72) NULL_loc)%I.

  Definition fill_info_api (api : loc) :=
    fill_spec m runtime int_value view_space (live_argument receiver)
      (λ p base, p = start base) index_value (λ v ro, int_value v (bool_to_Z ro)) initialized
      (int_binding status_code (fill_info_call api)).

  Definition size_post h p x w v : iProp Σ :=
    (receiver h x ∗ ∃ out after,
      ⌜size_during_export m x w out after ∧ index_value v (encode_result id (-1) out).1⌝ ∗
      runtime after (pending_error out) ∗
      match out with Returned _ => cleared_view p | Raised _ => view_space p end)%I.
End Views.
