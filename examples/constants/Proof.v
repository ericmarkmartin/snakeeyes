From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Constants.
From SnakeEyes.CAPI Require Import Unary Binary Reference Constants.
From SnakeEyes.Examples.Constants Require Import Code.

Definition constant_client access :=
  match access with StrongConstant => impl_client_constant
                  | BorrowConstant => impl_client_constant_borrowed end.

Definition singleton_client op :=
  match op with IsNone => impl_client_is_none | IsTrue => impl_client_is_true
              | IsFalse => impl_client_is_false end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : constant_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Lemma wp_constant access client api :
    fntbl_entry client (constant_client access api) -∗
    constant_spec model runtime owned_ref live address access api -∗
    constant_spec model runtime owned_ref live address access client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n w err Hv) "Hw".
    destruct access; iApply (wp_forward_scalar _ _ _ _ n with "Hfn"); try done;
      iApply ("Hapi" with "[] Hw"); done.
  Qed.

  Lemma wp_identity client api :
    fntbl_entry client (impl_client_is api) -∗ identity_spec runtime live address api -∗
    identity_spec runtime live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x y w err Hx Hy) "Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[] [] Hw"); done.
  Qed.

  Lemma wp_singleton op client api p x w err :
    borrowed live address w (Some x) (val_of_loc p) ->
    fntbl_entry client (singleton_client op api) -∗
    singleton_spec model runtime live address op api -∗ runtime w err -∗
    WP call_ptr client p {{ identity_post runtime x (constant_object model (singleton_of op)) w err }}.
  Proof.
    iIntros (Hx) "Hfn #Hapi Hw".
    destruct op; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "[] Hw"); done.
  Qed.

  Lemma wp_constant_true client get test v n c w err :
    val_to_Z v u32 = Some n -> constant_of_id n = Some c ->
    fntbl_entry client (impl_client_constant_true get test) -∗
    constant_spec model runtime owned_ref live address BorrowConstant get -∗
    singleton_spec model runtime live address IsTrue test -∗ runtime w err -∗
    WP Call (Val client) [Val v]
      {{ r, ⌜val_to_Z r i32 = Some (if c is CTrue then 1 else 0)⌝ ∗ runtime w err }}.
  Proof.
    iIntros (Hv Hc) "Hfn #Hget #Htest Hw".
    iPoseProof ("Hget" $! v n w err with "[] Hw") as "Hcall"; first done.
    iApply (wp_nested_scalar _ _ _ _ _ n with "Hfn Hcall"); first done.
    iIntros (ptr) "H". rewrite /constant_post Hc. iDestruct "H" as "(%Hlive & _ & Hw)".
    iPoseProof ("Htest" $! ptr (constant_object model c) w err with "[] Hw") as "Hcall";
      first by iPureIntro; apply Hlive.
    iApply (wp_wand with "Hcall"). iIntros (r) "[%H $]".
    destruct H as (k & Hk & Hid). apply true_constant in Hid. by subst k.
  Qed.

  (* XNewRef upgrades even this composed client to the full strong getter
     contract. An invalid ID still returns NULL with the original error. *)
  Lemma wp_promote_constant client get retain :
    fntbl_entry client (impl_client_promote_constant get retain) -∗
    constant_spec model runtime owned_ref live address BorrowConstant get -∗
    xnewref_spec runtime owned_ref live address retain -∗
    constant_spec model runtime owned_ref live address StrongConstant client.
  Proof.
    iIntros "#Hfn #Hget #Hretain !>" (v n w err Hv) "Hw".
    iPoseProof ("Hget" $! v n w err with "[] Hw") as "Hcall"; first done.
    iApply (wp_nested_scalar _ _ _ _ _ n with "Hfn Hcall"); first done.
    iIntros (ptr) "H". rewrite /constant_post. destruct (constant_of_id n) as [c|].
    - iDestruct "H" as "(%Hlive & _ & Hw)".
      iPoseProof ("Hretain" $! ptr (Some (constant_object model c)) w err with "[] Hw")
        as "Hcall"; first by iPureIntro; apply Hlive.
      iApply (wp_wand with "Hcall"). iIntros (r) "(%Hr & $ & $)".
      iPureIntro. intros later. unfold borrowed. rewrite Hr. apply Hlive.
    - iDestruct "H" as "[%Hnull H]". iDestruct "H" as (e after Hbad) "Hw".
      iPoseProof ("Hretain" $! ptr None after (Some e) with "[] Hw") as "Hcall"; first done.
      iApply (wp_wand with "Hcall"). iIntros (r) "(_ & %Hr & Hw)".
      iSplit; first done. iExists e, after. by iFrame.
  Qed.
End Clients.
