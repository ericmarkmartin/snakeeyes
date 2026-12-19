From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup Constants BuiltinHasattr Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods BuiltinHasattr Interop.
From SnakeEyes.Palladium Require Import PairEntry.
From SnakeEyes.CAPI Require Import Binding Keyed Status Lookup Constants.
From SnakeEyes.Examples.Lookup Require Import Code Proof.
From SnakeEyes.Examples.Constants Require Import Code Proof.

(* Compose two translated C wrappers at a runtime boundary. The first
   returns a checked scalar. The second obtains an owned singleton and
   runs only when the first succeeded. Each argument is still borrowed
   from the caller. Neither wrapper knows the representation of a slot. *)
Module CPresence.
  Definition boolean_index (b : bool) := i2v (if b then 2 else 1) u32.

  Section Clients.
    Context `{!refinedcG Σ}.
    Context {W O E : Type}.
    Variable constants : constant_model W O E.
    Variable model : lookup_model W O E.
    Variable runtime : W -> option E -> iProp Σ.
    Variable receiver owned : loc -> O -> iProp Σ.
    Variable unicode live : W -> O -> Prop.
    Variable address : W -> O -> loc.

    Definition hold x := (∃ p, owned p x)%I.
    Definition inspect (client : loc) : binding Σ (loc * loc) (api_result bool E) :=
      int_binding bool_code (key_expr client).
    Definition box (client : loc) :=
      PresenceEntry.from_constant constants boolean_index (constant_entry client).
    Definition entry check get := chain_binding (inspect check) (box get).

    Lemma wp_checked check api :
      fntbl_entry check (impl_client_has_attr_checked api) -∗
      presence_spec model runtime receiver unicode Attribute Propagate api -∗
      Iris.Lookup.presence_spec model runtime receiver unicode Attribute Propagate (inspect check).
    Proof.
      rewrite /inspect -presence_spec_equiv.
      iIntros "#Hfn #Hapi !>" (p q x n w Hname) "Hp Hq Hw".
      by iApply (wp_presence_client model runtime receiver unicode Attribute Propagate
        check api p q x n w Hname with "Hfn Hapi Hp Hq Hw").
    Qed.

    Lemma wp_box get api :
      fntbl_entry get (impl_client_constant api) -∗
      constant_spec constants runtime owned live address StrongConstant api -∗
      PresenceEntry.box_spec constants runtime hold (box get).
    Proof.
      iIntros "#Hfn #Hapi".
      iPoseProof (wp_constant constants runtime owned live address StrongConstant get api
        with "Hfn Hapi") as "H".
      iEval (rewrite constant_spec_equiv) in "H".
      iApply (PresenceEntry.box_constant with "H").
      - intros []; done.
      - iIntros (p x) "H". by iExists p.
    Qed.

    Theorem wp_hasattr check get check_api get_api p q x n w :
      unicode w n ->
      fntbl_entry check (impl_client_has_attr_checked check_api) -∗
      presence_spec model runtime receiver unicode Attribute Propagate check_api -∗
      fntbl_entry get (impl_client_constant get_api) -∗
      constant_spec constants runtime owned live address StrongConstant get_api -∗
      receiver p x -∗ receiver q n -∗ runtime w None -∗
      run_effect runtime (entry check get) (p,q)
        (BuiltinPresence.read constants model x n) w
        (λ out _, receiver p x ∗ receiver q n ∗ success_refs hold out).
    Proof.
      iIntros (Hname) "#Hcheck #Hpresence #Hget #Hconstant Hp Hq Hw".
      iApply (PresenceEntry.run_pair constants model runtime receiver hold unicode
        (inspect check) (box get) _ _ _ _ _ Hname with "[] [] Hp Hq Hw").
      - by iApply (wp_checked with "Hcheck Hpresence").
      - by iApply (wp_box with "Hget Hconstant").
    Qed.

    (* The dispatcher may restrict this entry to exactly two
       arguments and known Unicode keys. Other cases must be sent
       to a different implementation, including malformed calls. *)
    Theorem selected {Frame Native} (calls : call_semantics W O E Frame Native)
        tag (root : O -> iProp Σ) (encode : O -> loc) check get check_api get_api :
      PairEntry.routed (λ w _, unicode w)
        (BuiltinPresence.read constants model) calls tag ->
      (∀ x, root x -∗ receiver (encode x) x ∗ (receiver (encode x) x -∗ root x)) ->
      (∀ p x, owned p x -∗ root x) ->
      fntbl_entry check (impl_client_has_attr_checked check_api) -∗
      presence_spec model runtime receiver unicode Attribute Propagate check_api -∗
      fntbl_entry get (impl_client_constant get_api) -∗
      constant_spec constants runtime owned live address StrongConstant get_api -∗
      body_spec calls runtime root tag (PairEntry.entry encode (entry check get)).
    Proof.
      intros Hroute Hloan Hown. iIntros "#Hcheck #Hpresence #Hget #Hconstant".
      iApply (PairEntry.selected encode _ runtime receiver hold root _ _ calls tag
        Hroute Hloan).
      - iIntros (x) "H". iDestruct "H" as (p) "H". by iApply Hown.
      - iIntros "!>" (x n w Hname) "Hx Hn Hw".
        by iApply (wp_hasattr with "Hcheck Hpresence Hget Hconstant Hx Hn Hw").
    Qed.
  End Clients.
End CPresence.
