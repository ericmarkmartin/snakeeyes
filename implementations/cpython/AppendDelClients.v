From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringMutation.
From SnakeEyes.Iris Require Import AppendDel.
From SnakeEyes.CAPI Require Import Binary Indexed Reference StringMutation.
From SnakeEyes.CPython Require Import ReferenceCode Retain Release DropContinuation
  AppendDelBody AppendDelApi.
From SnakeEyes.Examples.StringMutation Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation spec := (append_api model runtime receiver owned).
  Local Notation stable := (append_stability model runtime (strong_slot owned)).

  (* The keep operation supplies the intermediate world. The actual
     nullable count decrement consumes the right reference there. *)
  Definition ad_dependencies kind first dec :=
    (spec kind Keep first ∗ ad_loan receiver owned ∗ stable kind ∗
      ∃ dealloc, xdecref_entries dec dealloc ∗
        release_counts runtime owned (release model) dealloc)%I.

  Theorem wp_counted_append_del kind api first dec :
    fntbl_entry api (append_del_body kind first dec) -∗ ad_dependencies kind first dec -∗
    spec kind Consume api.
  Proof.
    iIntros "Hfn (Hfirst & Hloan & Hstable & %dealloc & Hentries & Hcounts)".
    iDestruct "Hentries" as (d check) "(Hxdec & Hdec & Hcheck)".
    iApply (wp_append_and_del with "Hfn Hfirst [Hxdec Hdec Hcheck Hcounts] Hloan Hstable").
    by iApply (wp_Py_XDECREF with "Hxdec Hdec Hcheck Hcounts").
  Qed.

  Theorem wp_client_append_del kind client api first dec :
    fntbl_entry client (append_client kind Consume api) -∗
    fntbl_entry api (append_del_body kind first dec) -∗ ad_dependencies kind first dec -∗
    spec kind Consume client.
  Proof.
    iIntros "Hclient Hfn Hdeps".
    iApply (wp_append with "Hclient"). by iApply (wp_counted_append_del with "Hfn Hdeps").
  Qed.

  (* client_append_copy retains its caller's reference while the new
     one passes to PyUnicode_AppendAndDel, including the failure route. *)
  Theorem wp_client_append_copy client api first dec retain helper inc p q x y a b w :
    payload (strings (codecs model)) w x = Some a ->
    payload (strings (codecs model)) w y = Some b ->
    fntbl_entry client (impl_client_append_copy api retain) -∗
    fntbl_entry api (append_del_body Unicode first dec) -∗ ad_dependencies Unicode first dec -∗
    fntbl_entry retain (ReferenceCode.impl_Py_NewRef helper) -∗
    fntbl_entry helper (ReferenceCode.impl__Py_NewRef inc) -∗ fntbl_entry inc ReferenceCode.impl_Py_INCREF -∗
    argument_counts runtime receiver owned -∗
    strong_slot owned p (Some x) -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_pair client p q {{ _, live_argument receiver q (Some y) ∗ ∃ result next after,
      strong_slot owned p result ∗ runtime after next ∗
      ⌜append model (max_int ssize_t) Unicode Consume (Some x) (Some y) w None result next after⌝ ∗
      ⌜match result with
       | Some z => next = None ∧ string_view (strings (codecs model)) after z (a ++ b)
       | None => is_Some next
       end⌝ }}.
  Proof.
    iIntros (Hx Hy) "Hclient Hfn Hdeps Hretain Hhelper Hinc Hcounts Hp Hq Hw".
    iPoseProof (wp_counted_append_del with "Hfn Hdeps") as "Hadd".
    iPoseProof (wp_Py_NewRef with "Hretain Hhelper Hinc Hcounts") as "Hnew".
    by iApply (wp_append_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx Hy
      with "Hclient Hadd Hnew Hp Hq Hw").
  Qed.
End Clients.
