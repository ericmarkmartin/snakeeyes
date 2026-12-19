From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Unary Binary Reference HandleTable ExceptionSlot.
Require SnakeEyes.CAPI.TraceSlot.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Proof.

Section Counted.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable k : link.
  Variable tab : table Id.
  Variable physical : W -> gmultiset Id -> option Id -> iProp Σ.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab src).
  Local Notation get := (Iris.ExceptionSlot.value site m (Link k)).
  Local Notation unit_ref := (owned γ tab physical_ref).
  Local Notation receiver := (unit_ref ptr src).
  Local Notation current := (ExceptionSlot.state γ η site m (Link k) physical).
  Local Notation reads f := (reading γ η site m f tab physical physical_ref).
  Local Notation writes := (writing γ η site m (Link k) tab physical physical_ref).
  Local Notation get_api f := (getter γ η site m f tab physical physical_ref).
  Local Notation set_api := (setter γ η site m (Link k) tab physical physical_ref).
  Local Notation eligible w := (instance_of (view m) w src = Some src).
  Local Notation update := (replace m (Link k) src).

  Theorem wp_read f client api w rs err :
    fntbl_entry client (Proof.getter f api) -∗
    reads f api w rs err -∗ reads f client w rs err.
  Proof.
    iIntros "Hfn Hget Hr Hw". destruct f as [| |[]];
      iApply (wp_forward_ptr with "Hfn"); by iApply ("Hget" with "Hr Hw").
  Qed.

  Theorem wp_write client api w rs err value v :
    fntbl_entry client (Proof.setter k api) -∗
    writes api w rs err value v -∗ writes client w rs err value v.
  Proof.
    iIntros "Hfn Hset Hr Hv Hw".
    iApply (Proof.wp_forward_link unit_ref k client api ptr v value with "Hfn Hv").
    iIntros "Hv". by iApply ("Hset" with "Hr Hv Hw").
  Qed.

  Lemma wp_getter f client api :
    fntbl_entry client (Proof.getter f api) -∗ get_api f api -∗ get_api f client.
  Proof.
    iIntros "#Hfn #Hget !>" (w rs err) "Hok".
    by iApply (wp_read with "Hfn (Hget Hok)").
  Qed.

  Lemma wp_setter client api :
    fntbl_entry client (Proof.setter k api) -∗ set_api api -∗ set_api client.
  Proof.
    iIntros "#Hfn #Hset !>" (w rs err value v) "Hok".
    by iApply (wp_write with "Hfn (Hset Hok)").
  Qed.

  (* The first wrapper recovers a fresh reference or null. Giving its
     raw result straight back through the second wrapper restores the
     caller's original count, even for a self link. *)
  Theorem wp_assign_back fetch put reader writer w rs err :
    eligible w ->
    fntbl_entry fetch (Proof.getter (Link k) reader) -∗
    fntbl_entry put (Proof.setter k writer) -∗
    get_api (Link k) reader -∗ set_api writer -∗ receiver -∗ current w rs err -∗
    WP call_ptr fetch ptr {{ v,
      WP Call (Val put) [Val ptr; Val v] {{ _,receiver ∗
        ∃ t,⌜update (get w) w err t⌝ ∗ current t rs err }} }}.
  Proof.
    iIntros (Hok) "Hfetch Hput Hread Hwrite Hr Hw".
    iPoseProof (wp_getter with "Hfetch Hread") as "#Hget".
    iPoseProof (wp_setter with "Hput Hwrite") as "#Hset".
    iPoseProof ("Hget" $! w rs err with "[//] Hr Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hr & Hv & Hw)".
    by iApply ("Hset" $! w rs err (get w) v with "[//] Hr Hv Hw").
  Qed.

  (* A previous field may finalize and reenter the setter. The
     getter's reference is to the value in the actual return world. *)
  Theorem wp_write_read put fetch writer reader w rs err value v :
    eligible w -> (∀ t,update value w err t -> eligible t) ->
    fntbl_entry put (Proof.setter k writer) -∗
    fntbl_entry fetch (Proof.getter (Link k) reader) -∗
    set_api writer -∗ get_api (Link k) reader -∗ receiver -∗ optional_ref unit_ref value v -∗
    current w (register rs value) err -∗
    WP Call (Val put) [Val ptr; Val v] {{ _,∃ t,⌜update value w err t⌝ ∗
      WP call_ptr fetch ptr {{ u,receiver ∗ optional_ref unit_ref (get t) u ∗
        current t (register rs (get t)) err }} }}.
  Proof.
    iIntros (Hok Hstill) "Hput Hfetch Hwrite Hread Hr Hv Hw".
    iPoseProof (wp_setter with "Hput Hwrite") as "#Hset".
    iPoseProof (wp_getter with "Hfetch Hread") as "#Hget".
    iPoseProof ("Hset" $! w rs err value v with "[//] Hr Hv Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "[Hr H]".
    iDestruct "H" as (t Hstep) "Hw". iExists t. iSplit; first done.
    iApply ("Hget" $! t rs err with "[] Hr Hw"). by iPureIntro; apply Hstill.
  Qed.
  Local Notation trace_write :=
    (TraceSlot.writing γ η site m tab physical physical_ref).
  Local Notation trace_api :=
    (TraceSlot.setter γ η site m tab physical physical_ref).

  Theorem wp_trace client api w rs value :
    fntbl_entry client (impl_client_set_trace api) -∗
    trace_write api w rs value -∗ trace_write client w rs value.
  Proof.
    iIntros "Hfn Hset Hr Hv Hw". iApply (wp_forward_pair with "Hfn").
    by iApply ("Hset" with "Hr Hv Hw").
  Qed.

  Theorem wp_trace_setter client api :
    fntbl_entry client (impl_client_set_trace api) -∗ trace_api api -∗ trace_api client.
  Proof.
    iIntros "#Hfn #Hset !>" (w rs value) "Hok".
    by iApply (wp_trace with "Hfn (Hset Hok)").
  Qed.
End Counted.
