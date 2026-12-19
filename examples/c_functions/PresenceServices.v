From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Constants Lookup.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary Lookup.
From SnakeEyes.CPython Require Import PresenceCode ReleaseCode ReferenceCounts
  ConstantCounts OptionalAttrFrame OptionalAttrRoute OptionalAttrIndicator OptionalAttrApi.
From SnakeEyes.Examples.Lookup Require Import Code Proof.
From SnakeEyes.Examples.CFunctions Require Import PresencePhysical PresenceIndicator.

(* Compose the reusable C API contracts, separately from the exact
   one-shot programs in PresenceWalk. The same dictionary service
   supports a returned optional reference or a discarded hit. *)
Module PresenceServices.
  Section Services.
    Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
    Context {W : Type}.
    Variable constants : constant_model W Id Id.
    Variable model : lookup_model W Id Id.
    Variable γ : object_names.
    Variable heap : W -> object_heap Id.
    Variable ptr : Id -> loc.
    Variable outside : object_heap Id -> Id -> nat.
    Variable kind : W -> Id -> loc.
    Variable tls thread table : loc.
    Variable rest : W -> option Id -> iProp Σ.
    Variable unicode : W -> Id -> Prop.
    Local Notation state := (PresenceIndicator.state ptr kind tls thread rest).
    Local Notation runtime := (constant_runtime constants γ heap ptr outside state table).
    Local Notation owned := (counted_owned γ ptr).

    Lemma probe e : attr_probe state e -∗ attr_probe runtime e.
    Proof.
      iIntros "#H !>" (w err) "[Htable Hw]".
      iDestruct "Hw" as (rs) "(Hs & Hcounts & Hupper & Hstate)".
      iApply (wp_wand with "(H Hstate)"). iIntros (v) "Hread".
      iDestruct "Hread" as (exc Hv) "(Htest & Hz & Hstate)".
      iExists exc. iFrame "Htest Hz Htable". iSplit; first done. iExists rs. by iFrame.
    Qed.

    (* This profile applies where all receivers covered by the
       loans have generic attribute dispatch at the lookup site. *)
    Definition dictionary api :=
      (∃ e inner get,
        fntbl_entry api (optional_attribute e) ∗ attr_checks e ∗
        PresenceIndicator.entries tls e inner get ∗
        attr_walker model runtime owned owned unicode e)%I.

    Theorem optional api :
      dictionary api -∗ optional_spec model runtime owned owned unicode Attribute api.
    Proof.
      iIntros "H". iDestruct "H" as (e inner get) "(Hfn & Hchecks & Hentries & Hwalk)".
      iApply (wp_optional_attr_api with "Hfn Hchecks Hwalk [Hentries]").
      iApply probe. by iApply (PresenceIndicator.probe _ _ _ _ _ _ inner get with "Hentries").
    Qed.

    Lemma keep_hit client api p q x key w :
      unicode w key ->
      fntbl_entry client (impl_client_optional_attr api) -∗ dictionary api -∗
      owned p x -∗ owned q key -∗ runtime w None -∗
      WP call_pair client p q {{ v, ∃ out after,
         optional_post model runtime owned owned Attribute p q x key w out after v }}.
    Proof.
      iIntros (Hkey) "Hclient Hget Hp Hq Hw".
      iApply (wp_optional_client model runtime owned owned unicode Attribute
        client api p q x key w Hkey with "Hclient [Hget] Hp Hq Hw").
      by iApply optional.
    Qed.

    Lemma discard_hit api get xdec dec dealloc test :
      fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗ dictionary get -∗
      fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) -∗
      fntbl_entry dec (ReleaseCode.impl_Py_DECREF dealloc test) -∗
      fntbl_entry test impl_snakeeyes_immortal_bit -∗
      PhysicalPresence.finalizer constants model γ heap ptr outside state table dealloc -∗
      PhysicalPresence.services constants model γ heap ptr outside state table
        unicode Attribute api.
    Proof.
      iIntros "Hapi Hget Hx Hdec Htest Hlast".
      iExists get,xdec,dec,dealloc,test. iFrame "Hapi Hx Hdec Htest Hlast".
      by iApply optional.
    Qed.
  End Services.
End PresenceServices.
