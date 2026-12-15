From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Lookup FilteredLookup HookOverride.
From SnakeEyes.CAPI Require Import Binary Reference Lookup.
From SnakeEyes.Examples.Lookup Require Import Code Proof Filtered.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : hook_world -> option unit -> iProp Σ.
  Variable receiver owns : loc -> nat -> iProp Σ.
  Variable unicode : hook_world -> nat -> Prop.
  Variable client api p name : loc.
  Local Notation lookup := (optional_lookup switching_lookup Attribute 2%nat 6%nat).
  Local Notation result value next := (λ v,
    receiver p 2%nat ∗ receiver name 6%nat ∗ optional_ref owns (Some value) v ∗
      runtime next None)%I.

  (* The getter changes the class and raises. The captured fallback
     still runs and returns a new reference to the name. *)
  Lemma wp_prior_descriptor :
    unicode hook_start 6%nat ->
    fntbl_entry client (impl_client_attr api) -∗
    get_spec switching_lookup runtime receiver owns unicode Attribute api -∗
    receiver p 2%nat -∗ receiver name 6%nat -∗ runtime hook_start None -∗
    WP call_pair client p name {{ result 6%nat hook_first }}.
  Proof.
    iIntros (Hname) "Hfn Hapi Hp Hname Hw".
    iPoseProof (wp_get_client switching_lookup runtime receiver owns unicode Attribute
      client api p name 2%nat 6%nat hook_start Hname with "Hfn Hapi Hp Hname Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "H".
    destruct (proj1 (first_hook out after) Hstep) as [-> ->]. iExact "H".
  Qed.

  (* The following optional lookup uses the updated class and returns
     the receiver, with its argument loan returned independently. *)
  Lemma wp_new_descriptor :
    unicode hook_first 6%nat ->
    fntbl_entry client (impl_client_optional_attr api) -∗
    optional_spec switching_lookup runtime receiver owns unicode Attribute api -∗
    receiver p 2%nat -∗ receiver name 6%nat -∗ runtime hook_first None -∗
    WP call_pair client p name {{ result 2%nat hook_second }}.
  Proof.
    iIntros (Hname) "Hfn Hapi Hp Hname Hw".
    have Hlookup : effect_at lookup hook_first (Returned (Some 2%nat)) hook_second.
    { eapply optional_slot_found; [done|exact second_hook]. }
    iPoseProof (wp_optional_client switching_lookup runtime receiver owns unicode Attribute
      client api p name 2%nat 6%nat hook_first Hname with "Hfn Hapi Hp Hname Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after) "($ & $ & %Hstep & H)".
    destruct (proj1 (Hlookup out after) Hstep) as [-> ->]. iExact "H".
  Qed.

  Lemma wp_hook_presence policy :
    unicode hook_start 6%nat ->
    fntbl_entry client (presence_client Attribute policy api) -∗
    presence_spec switching_lookup runtime receiver unicode Attribute policy api -∗
    receiver p 2%nat -∗ receiver name 6%nat -∗ runtime hook_start None -∗
    WP call_pair client p name {{ v, receiver p 2%nat ∗ receiver name 6%nat ∗
      ⌜val_to_Z v i32 = Some 1⌝ ∗ runtime hook_first None }}.
  Proof.
    intros Hname.
    apply (wp_hit_released _ _ _ _ _ _ _ _ _ _ _ Attribute policy 6%nat hook_first _ Hname).
    - eapply optional_slot_found; [done|exact first_hook].
    - by intros.
  Qed.
End Clients.
