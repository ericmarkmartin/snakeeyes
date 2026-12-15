From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCode ReferenceCounts
  BufferRequest BufferFillFrame BufferFillOwner BufferFill BufferRegistration.
From SnakeEyes.Examples.BufferAccess Require Import Code Proof.

Section Client.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable start : B -> loc.
  Variable format : loc -> list Z -> iProp Σ.

  Lemma wp_fill_client client api env :
    fntbl_entry client (impl_client_fill api) -∗ fntbl_entry api (fill_body env) -∗
    fill_dependencies m runtime receiver owned format env -∗
    fill_info_api m runtime receiver owned start format client.
  Proof.
    iIntros "Hclient Hapi Hdeps". iApply (wp_fill with "Hclient").
    by iApply (wp_PyBuffer_FillInfo with "Hapi Hdeps").
  Qed.
End Client.

Section Counted.
  Context {B K E : Type}
    `{Countable Id, Countable T, !objectsG Σ Id, !refinedcG Σ,
      !ghost_mapG Σ T (export_view Id B)}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable m : access_model (object_heap Id) Id B K T E.
  Variable start : B -> loc.

  Definition fill_runtime env :=
    registered_runtime (T:=T) (B:=B) γ κ ptr outside (format_runtime rest (fill_fmt env)).

  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).

  Lemma counted_byte_format env :
    ⊢ byte_format (fill_runtime env) shareable_string (fill_fmt env).
  Proof.
    iIntros "!>" (w) "Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Htable & Hrest)".
    iDestruct (shared_byte_format rest (fill_fmt env) with "Hrest")
      as "(%Hnz & Hfmt & Hrest)".
    iFrame "Hfmt". iSplit; first done. iExists roots. by iFrame.
  Qed.

  Lemma counted_fill_dependencies env xinc inc :
    fntbl_entry (fill_retain env) (ReferenceCode.impl__Py_XNewRef xinc) -∗
    fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) -∗ fntbl_entry inc ReferenceCode.impl_Py_INCREF -∗
    bad_request_spec (fill_runtime env) (buffer_failure m BadFlags)
      (fill_bad env) (fill_filename env) 772 -∗
    readonly_spec (fill_runtime env) (buffer_failure m ReadOnly) env -∗
    fill_dependencies m (fill_runtime env) receiver owned shareable_string env.
  Proof.
    iIntros "Hhelper Hxinc Hinc Hbad Hro". iFrame "Hbad Hro".
    iSplitL; last iApply counted_byte_format.
    iApply (clone_counts with "Hhelper Hxinc Hinc"). iApply counted_arguments.
  Qed.

  Theorem wp_counted_fill_client client api env xinc inc :
    fntbl_entry client (impl_client_fill api) -∗ fntbl_entry api (fill_body env) -∗
    fntbl_entry (fill_retain env) (ReferenceCode.impl__Py_XNewRef xinc) -∗
    fntbl_entry xinc (ReferenceCode.impl_Py_XINCREF inc) -∗
    fntbl_entry inc ReferenceCode.impl_Py_INCREF -∗
    bad_request_spec (fill_runtime env) (buffer_failure m BadFlags)
      (fill_bad env) (fill_filename env) 772 -∗
    readonly_spec (fill_runtime env) (buffer_failure m ReadOnly) env -∗
    fill_info_api m (fill_runtime env) receiver owned start shareable_string client.
  Proof.
    iIntros "Hclient Hapi Hhelper Hxinc Hinc Hbad Hro".
    iApply (wp_fill_client with "Hclient Hapi").
    by iApply (counted_fill_dependencies with "Hhelper Hxinc Hinc Hbad Hro").
  Qed.
End Counted.
