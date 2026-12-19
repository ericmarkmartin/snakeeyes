From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls VectorCall.
From SnakeEyes.CAPI Require Import Calls VectorCall.
From SnakeEyes.CPython Require Import Thread TruthCode VectorFields VectorBridge
  MakeTpCallFrame MakeTpCallNoArgs BoundCallCode BoundCall PackedCallFrame PackedCall
  KeywordBinding KeywordSlot KeywordPublic.
Require SnakeEyes.Examples.VectorCall.Proof SnakeEyes.Examples.Calls.Proof.

Section Clients.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable resolve : W -> Id -> option addr.
  Local Notation target := (vector_target_access m runtime receiver resolve).
  Local Notation services := (kw_services m runtime receiver owned address resolve).

  Theorem run_client_packed env e mt dict client api size t :
    fntbl_entry client (Examples.VectorCall.Code.impl_client_packed api) -∗
    pk_entries env e api -∗ thread_get runtime (vc_get env) t -∗ target -∗
    services mt dict (pk_invoke e) size t -∗ packed_api m runtime receiver owned client.
  Proof.
    iIntros "Hclient Hapi Hget Htarget Hservices".
    iApply (Examples.VectorCall.Proof.wp_packed with "Hclient").
    by iApply (wp_PyVectorcall_Call_packed with "Hapi Hget Htarget Hservices").
  Qed.

  Theorem run_client_kwargs env mt dict client api internal vector get size t check nested entered :
    fntbl_entry client (Examples.Calls.Code.impl_client_kwargs api) -∗
    fntbl_entry api (impl_PyObject_Call internal get) -∗
    bc_entries mt dict vector env internal -∗ fntbl_entry (mt_type mt) impl_Py_TYPE -∗
    thread_get runtime get t -∗ target -∗ services mt dict vector size t -∗
    mt_checks check runtime nested owned entered mt t -∗
    kw_slots m runtime nested receiver owned check mt t -∗
    kwargs_spec (calls m) runtime receiver owned client.
  Proof.
    iIntros "Hclient Hapi Hcode Htype Hget Htarget Hservices Hdepth Hslots".
    iApply (Examples.Calls.Proof.wp_kwargs with "Hclient").
    by iApply (wp_PyObject_Call_kwargs with "Hapi Hcode Htype Hget Htarget Hservices Hdepth Hslots").
  Qed.
End Clients.
