From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Reference Forward HandleTable ExceptionSlot.
Require SnakeEyes.CAPI.ArgsSlot.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.SlotAccess.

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
  Local Notation ref := (owned γ tab physical_ref).
  Local Notation receiver := (ref ptr src).
  Local Notation state := (ExceptionSlot.state γ η site m Args physical).
  Local Notation get_api := (getter γ η site m Args tab physical physical_ref).
  Local Notation set_api := (ArgsSlot.setter γ η site m tab physical physical_ref).
  Local Notation writes := (ArgsSlot.writing γ η site m tab physical physical_ref).
  Local Notation eligible w := (instance_of (view m) w src = Some src).
  Local Notation update x := (replace m Args src (Some x)).

  Theorem wp_write client api w rs err x :
    fntbl_entry client (impl_client_set_args api) -∗
    writes api w rs err x -∗ writes client w rs err x.
  Proof.
    iIntros "Hfn Hapi Hr Hx Hw".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc ptr; val_of_loc (address tab x)] with "Hfn"); [check_forwarder|check_arguments|].
    by iApply ("Hapi" with "Hr Hx Hw").
  Qed.

  Theorem wp_setter client api :
    fntbl_entry client (impl_client_set_args api) -∗ set_api api -∗ set_api client.
  Proof.
    iIntros "#Hfn #Hset !>" (w rs err x) "Hok".
    by iApply (wp_write with "Hfn (Hset Hok)").
  Qed.

  (* Follow the actual getter and setter client bodies. An old tuple's
     last element can run a finalizer and install different arguments. *)
  Theorem wp_read_back put fetch writer reader w rs err x :
    eligible w -> (∀ t,update x w err t -> eligible t) ->
    fntbl_entry put (impl_client_set_args writer) -∗
    fntbl_entry fetch (impl_client_args reader) -∗
    set_api writer -∗ get_api reader -∗ receiver -∗ ref (address tab x) x -∗ state w rs err -∗
    WP call_pair put ptr (address tab x) {{ _,∃ t,⌜update x w err t⌝ ∗
      WP call_ptr fetch ptr {{ v,receiver ∗ ref (address tab x) x ∗
        optional_ref ref (Some (args m t src)) v ∗
        state t (register rs (Some (args m t src))) err }} }}.
  Proof.
    iIntros (Hok Hstill) "Hput Hfetch Hwrite Hread Hr Hx Hw".
    iPoseProof (wp_setter with "Hput Hwrite") as "#Hset".
    iPoseProof (SlotAccess.wp_getter γ η site m tab physical physical_ref Args fetch reader
      with "Hfetch Hread") as "#Hget".
    iPoseProof ("Hset" $! w rs err x with "[//] Hr Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "(Hr & Hx & H)".
    iDestruct "H" as (t Hstep) "Hw". iExists t. iSplit; first done.
    iPoseProof ("Hget" $! t rs err with "[] Hr Hw") as "H"; first by iPureIntro; apply Hstill.
    iApply (wp_wand with "H"). iIntros (v) "(Hr & Hv & Hw)". by iFrame.
  Qed.
End Counted.
