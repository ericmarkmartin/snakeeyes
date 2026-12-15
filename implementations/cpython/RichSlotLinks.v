From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls Methods MethodComparison.
From SnakeEyes.CAPI Require Import Calls.
From SnakeEyes.CPython Require Import Thread MethodLookupFrame MethodLookupModel MethodLookup
  CompareFrame CompareIdentity CompareTruth CompareEnter CompareClients
  RichFrame RichModel RichTypes RichInvoke RichResult RichFallback RichDispatch RichClients
  RichSlotFrame RichSlotModel RichSlotLookup RichSlot.
From SnakeEyes.Examples.Calls Require Import Code.

Section Method.
  Context {W A E : Type} `{Countable Id, !refinedcG Σ}.
  Variable methods : method_model W Id A E.
  Variable protocol : comparison_protocol W Id E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable receiver owned descriptor_owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable identifier : comparison -> loc.
  Variable getter : A -> addr.
  Variable lookup : lookup_symbols.
  Variable env : rich_slot_symbols.
  Variable vector t : loc.

  Local Notation model := (method_comparisons methods protocol).
  Local Notation truth := (result_truth protocol).
  Local Notation release := (release_comparison protocol).

  (* One implementation of lookup_maybe_method handles all six
     entries in name_op. Descriptor lookup and tp_descr_get may each
     have a different contract at every interned identifier. *)
  Definition rs_method_entries : iProp Σ :=
    (⌜rs_lookup env = ml_lookup lookup⌝ ∗ lookup_code lookup ∗
      thread_get nested (rs_get env) t ∗ rs_names_access nested env identifier ∗
      rs_target_live nested target_owned ∗
      ∀ op, search_entries methods (comparison_name op) nested receiver descriptor_owned
        lookup (identifier op) ∗
        descriptor_entries methods (comparison_name op) nested receiver descriptor_owned
          target_owned getter lookup)%I.

  Lemma rs_method_lookup :
    rs_method_entries -∗ rs_lookup_support methods nested receiver target_owned env identifier t.
  Proof.
    iIntros "(%Haddr & #Hcode & Hget & Hnames & Hlive & #Hops)".
    iFrame "Hget Hnames Hlive". iIntros (op).
    iDestruct ("Hops" $! op) as "[Hsearch Hdescriptor]".
    rewrite Haddr. by iApply (wp_lookup_maybe_method with "Hcode Hsearch Hdescriptor").
  Qed.

  Variable class : W -> Id -> loc.
  Variable subclass : W -> loc -> loc -> bool.
  Variable installed : W -> loc -> bool.
  Variable slot : addr.
  Local Notation slots := (rs_slots methods protocol class subclass installed slot).

  Definition rs_implementation : iProp Σ :=
    (fntbl_entry (fn_loc slot) (rich_slot_body env) ∗ rs_method_entries ∗
      rs_clear_support protocol nested owned env ∗
      rs_call_support methods nested receiver owned target_owned env vector t)%I.

  Lemma rs_method_callbacks :
    rs_implementation -∗ rd_callbacks slots nested receiver owned.
  Proof.
    iIntros "(Hslot & Hsearch & Hclear & Hcall)".
    iApply rs_callbacks. iPoseProof (rs_method_lookup with "Hsearch") as "Hlookup".
    by iApply (wp_slot_tp_richcompare with "Hslot Hlookup Hclear Hcall").
  Qed.

  Variable rd : rich_symbols.
  Variable cmp : compare_symbols.
  Variable cb : bool_symbols.
  Variable entered : iProp Σ.

  Definition rs_dispatch_entries : iProp Σ :=
    (rd_class_entries slots nested receiver rd ∗ rd_slot_fields slots nested receiver ∗
      rd_swap_access nested rd ∗ rs_implementation ∗ rd_singleton model nested owned rd ∗
      rd_drop_spec model slots nested owned rd ∗ rd_defaults model nested receiver owned rd t)%I.

  Lemma rs_dispatch :
    rs_dispatch_entries -∗ rich_entries model slots nested receiver owned rd t.
  Proof.
    iIntros "(Hclasses & Hslots & Hswap & Himpl & Hsingleton & Hdrop & Hdefaults)".
    iPoseProof (rs_method_callbacks with "Himpl") as "Hcallbacks". by iFrame.
  Qed.

  Definition rs_clients api : iProp Σ :=
    (compare_identity model runtime receiver ∗ thread_get runtime (cmp_thread cmp) t ∗
      cmp_enter_spec model runtime nested cmp t entered ∗
      cmp_leave_spec runtime nested cmp t entered ∗
      fntbl_entry (cmp_dispatch cmp) (rich_body rd) ∗ rs_dispatch_entries ∗
      cb_helpers truth release runtime owned cb ∗
      fntbl_entry (cb_compare cb) (compare_body cmp) ∗
      fntbl_entry api (compare_bool_body cb))%I.

  (* The C clients call the exported APIs, the recursive dispatcher,
     the generic comparison slot, method lookup and vectorcall_unbound.
     The remaining callback executes at _PyObject_VectorcallTstate. *)
  Theorem wp_method_comparisons api client as_bool :
    rs_matches methods protocol class subclass installed ->
    rs_clients api -∗
    fntbl_entry client (impl_client_compare (cb_compare cb)) -∗
    fntbl_entry as_bool (impl_client_compare_bool api) -∗
    comparison_spec runtime receiver owned model Rich client ∗
    comparison_spec runtime receiver owned model RichBool as_bool.
  Proof.
    iIntros (Hmatch) "(Hid & Hget & Henter & Hleave & Hbody & Hdispatch & Hcb & Hcmp & Hapi)
      Hclient Hbool".
    iPoseProof (rs_dispatch with "Hdispatch") as "Hslots".
    iApply (wp_dispatched_comparisons model slots truth release runtime nested receiver owned
      cmp cb rd t entered api client as_bool with "[-Hclient Hbool] Hclient Hbool").
    - by apply rs_agreement.
    - apply method_cb_cleanup.
    - by iFrame.
  Qed.
End Method.
