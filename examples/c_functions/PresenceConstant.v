From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Lookup Constants BuiltinHasattr.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods Interop BuiltinHasattr.
From SnakeEyes.CAPI Require Import Unary Lookup Constants.
From SnakeEyes.CPython Require Import ConstantCode Constant ConstantCounts ReferenceCounts.
From SnakeEyes.Palladium Require Import PairEntry.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.Constants Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import PresenceClients.

(* Only constant IDs 1 and 2 occur in this program. Reach the actual
   CPython table read without assuming that invalid IDs are handled.
   The saturated physical count backs a fresh logical root. *)
Module CountedPresence.
  Section Constants.
    Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
    Context {W : Type}.
    Variable constants : constant_model W Id Id.
    Variable γ : object_names.
    Variable heap : W -> object_heap Id.
    Variable ptr : Id -> loc.
    Variable outside : object_heap Id -> Id -> nat.
    Variable rest : W -> option Id -> iProp Σ.
    Variable table : loc.
    Local Notation runtime := (constant_runtime constants γ heap ptr outside rest table).
    Local Notation owned := (counted_owned γ ptr).
    Local Notation hold := (root γ).

    Lemma wp_boolean get api filename bad :
      constant_lifetime constants heap ->
      fntbl_entry get (impl_client_constant api) -∗
      fntbl_entry api (impl_Py_GetConstant table filename bad) -∗
      PresenceEntry.box_spec constants runtime hold (CPresence.box constants get).
    Proof.
      intros Hlife. iIntros "#Hget #Hapi !>" (b w) "Hw".
      pose n := if b then 2%Z else 1%Z.
      pose c := if b then CTrue else CFalse.
      have Hv : val_to_Z (CPresence.boolean_index b) u32 = Some n by destruct b.
      have Hc : constant_of_id n = Some c by destruct b.
      iApply (wp_forward_scalar u32 get api _ n with "Hget"); first done.
      iPoseProof (wp_valid_constant constants runtime owned (resident heap) (λ _, ptr)
        StrongConstant api table filename bad _ n c w None Hv Hc with
        "Hapi [] [] Hw") as "Hread".
      - by iApply counted_constant_view.
      - by iApply counted_constant_grant.
      - iApply (wp_wand with "Hread"). iIntros (v) "Hr".
        destruct b; iDestruct "Hr" as "(_ & Href & Hw)";
          iDestruct "Href" as (p) "[_ [_ Hroot]]"; by iFrame.
    Qed.

    Variable model : lookup_model W Id Id.
    Variable valid : W -> Id -> Prop.

    Lemma selected {Frame Native} (calls : call_semantics W Id Id Frame Native)
        tag check get check_api get_api filename bad :
      constant_lifetime constants heap ->
      PairEntry.routed (λ w _, valid w)
        (BuiltinPresence.read constants model) calls tag ->
      fntbl_entry check (impl_client_has_attr_checked check_api) -∗
      presence_spec model runtime owned valid Attribute Propagate check_api -∗
      fntbl_entry get (impl_client_constant get_api) -∗
      fntbl_entry get_api (impl_Py_GetConstant table filename bad) -∗
      body_spec calls runtime hold tag (PairEntry.entry ptr (CPresence.entry constants check get)).
    Proof.
      intros Hlife Hroute. iIntros "#Hcheck #Hpresence #Hget #Hapi".
      iApply (PairEntry.selected ptr _ runtime owned hold hold _ _ calls tag Hroute).
      - iIntros (x) "Hx". iSplitL "Hx"; first by iFrame. by iIntros "[_ $]".
      - by iIntros (x) "$".
      - iIntros "!>" (x n w Hvalid) "Hx Hn Hw".
        iApply (PresenceEntry.run_pair constants model runtime owned hold valid
          (CPresence.inspect check) (CPresence.box constants get) _ _ _ _ _ Hvalid
          with "[] [] Hx Hn Hw").
        + by iApply (CPresence.wp_checked with "Hcheck Hpresence").
        + by iApply (wp_boolean _ _ _ _ Hlife with "Hget Hapi").
    Qed.
  End Constants.
End CountedPresence.
