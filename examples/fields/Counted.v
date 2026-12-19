From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.ContextField.
From SnakeEyes.CAPI Require Import Unary Reference HandleTable ContextField.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Proof SnakeEyes.Examples.Fields.SlotAccess.

Section Counted.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable physical : W -> gmultiset Id -> option Id -> iProp Σ.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab src).
  Local Notation get := (Iris.ContextField.context site m).
  Local Notation unit_ref := (owned γ tab physical_ref).
  Local Notation receiver := (unit_ref ptr src).
  Local Notation current := (ContextField.state γ η site m physical).
  Local Notation reads := (reading γ η site m tab physical physical_ref).
  Local Notation writes := (writing γ η site m tab physical physical_ref).
  Local Notation get_api := (getter γ η site m tab physical physical_ref).
  Local Notation set_api := (setter γ η site m tab physical physical_ref).
  Local Notation eligible w := (instance_of (view m) w src = Some src).
  Local Notation update := (replace m (Link ContextLink) src).

  Theorem wp_read client api w rs err :
    fntbl_entry client (impl_client_context api) -∗
    reads api w rs err -∗ reads client w rs err.
  Proof.
    exact (SlotAccess.wp_read γ η site m tab physical physical_ref (Link ContextLink) client api w rs err).
  Qed.

  Theorem wp_write client api w rs err value v :
    fntbl_entry client (impl_client_set_context api) -∗
    writes api w rs err value v -∗ writes client w rs err value v.
  Proof.
    exact (SlotAccess.wp_write γ η site m ContextLink tab physical physical_ref client api w rs err value v).
  Qed.

  Lemma wp_getter client api :
    fntbl_entry client (impl_client_context api) -∗ get_api api -∗ get_api client.
  Proof.
    exact (SlotAccess.wp_getter γ η site m tab physical physical_ref (Link ContextLink) client api).
  Qed.

  Lemma wp_setter client api :
    fntbl_entry client (impl_client_set_context api) -∗ set_api api -∗ set_api client.
  Proof.
    exact (SlotAccess.wp_setter γ η site m ContextLink tab physical physical_ref client api).
  Qed.

  (* The first wrapper recovers a fresh reference or null. Giving its
     raw result straight back through the second wrapper restores the
     caller's original count, even for a self-context. *)
  Theorem wp_assign_back fetch put reader writer w rs err :
    eligible w ->
    fntbl_entry fetch (impl_client_context reader) -∗
    fntbl_entry put (impl_client_set_context writer) -∗
    get_api reader -∗ set_api writer -∗ receiver -∗ current w rs err -∗
    WP call_ptr fetch ptr {{ v,
      WP Call (Val put) [Val ptr; Val v] {{ _,receiver ∗
        ∃ t,⌜update (get w) w err t⌝ ∗ current t rs err }} }}.
  Proof.
    exact (SlotAccess.wp_assign_back γ η site m ContextLink tab physical physical_ref
      fetch put reader writer w rs err).
  Qed.

  (* A previous context may finalize and reenter the setter. The
     getter's reference is to the value in the actual return world. *)
  Theorem wp_write_read put fetch writer reader w rs err value v :
    eligible w -> (∀ t,update value w err t -> eligible t) ->
    fntbl_entry put (impl_client_set_context writer) -∗
    fntbl_entry fetch (impl_client_context reader) -∗
    set_api writer -∗ get_api reader -∗ receiver -∗ optional_ref unit_ref value v -∗
    current w (register rs value) err -∗
    WP Call (Val put) [Val ptr; Val v] {{ _,∃ t,⌜update value w err t⌝ ∗
      WP call_ptr fetch ptr {{ u,receiver ∗ optional_ref unit_ref (get t) u ∗
        current t (register rs (get t)) err }} }}.
  Proof.
    exact (SlotAccess.wp_write_read γ η site m ContextLink tab physical physical_ref
      put fetch writer reader w rs err value v).
  Qed.
End Counted.
