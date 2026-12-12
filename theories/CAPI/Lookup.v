From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup.
From SnakeEyes.CAPI Require Import Binary Reference Status.

Section Lookup.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : lookup_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  (* The attribute API requires a Unicode name. Item keys can be arbitrary. *)
  Variable unicode : World -> Object -> Prop.
  Definition valid_key kind w key :=
    match kind with Attribute => unicode w key | Item => True end.

  Definition get_post kind p q obj key w v : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ∃ out after,
      ⌜get model kind obj key w out after⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Definition get_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p q obj key w, ⌜valid_key kind w key⌝ -∗
       receiver p obj -∗ receiver q key -∗ runtime w None -∗
       WP call_pair api p q {{ get_post kind p q obj key w }})%I.

  Definition presence_post kind policy p q obj key w v : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ∃ out after,
      ⌜presence model kind obj key w policy out after⌝ ∗
      int_result runtime bool_code out after v)%I.

  Definition presence_spec kind policy (api : loc) : iProp Σ :=
    (□ ∀ p q obj key w, ⌜valid_key kind w key⌝ -∗
       receiver p obj -∗ receiver q key -∗ runtime w None -∗
       WP call_pair api p q {{ presence_post kind policy p q obj key w }})%I.

  Lemma wp_reporting_presence kind api p q obj key w :
    valid_key kind w key ->
    presence_spec kind ReportUnraisable api -∗ receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair api p q {{ v, receiver p obj ∗ receiver q key ∗ ∃ (b : bool) after,
      ⌜presence model kind obj key w ReportUnraisable (Returned b) after⌝ ∗
      ⌜val_to_Z v i32 = Some (if b then 1 else 0)⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hkey) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" with "[] Hp Hq Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & Hpost)".
    iDestruct "Hpost" as (out after Hpresence) "Hresult".
    destruct (reported_success _ _ _ _ _ _ _ Hpresence) as [b ->].
    iExists b, after. by iFrame.
  Qed.

  Definition optional_post kind p q obj key w out after v : iProp Σ :=
    (receiver p obj ∗ receiver q key ∗ ⌜optional_lookup model kind obj key w out after⌝ ∗
      let '(value, err) := encode_result id None out in
      optional_ref owned_ref value v ∗ runtime after err)%I.

  (* A writable, possibly uninitialized output slot is initialized on all
     three paths. Only a successful hit transfers a strong reference. *)
  Definition optional_spec kind (api : loc) : iProp Σ :=
    (□ ∀ (p q slot : loc) obj key w, ⌜valid_key kind w key⌝ -∗
       receiver p obj -∗ receiver q key -∗ runtime w None -∗ slot ↦|void*| -∗
       WP Call (Val api) [Val p; Val q; Val slot] {{ status, ∃ out after (ptr : loc),
         ⌜val_to_Z status i32 = Some (optional_status out)⌝ ∗ slot ↦ val_of_loc ptr ∗
         optional_post kind p q obj key w out after (val_of_loc ptr) }})%I.
End Lookup.
