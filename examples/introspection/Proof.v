From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text StringBuffers Alias Introspection.
From SnakeEyes.Iris Require Import Contract Introspection.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch Reference StringBuffers Introspection.
From SnakeEyes.Examples.Introspection Require Import Code.

Section Directory.
  Context `{!refinedcG Σ} {W Slot E : Type} `{Countable Id}.
  Variable m : dir_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.

  Lemma wp_directory client api :
    fntbl_entry client (impl_client_directory api) -∗
    directory_api m runtime receiver owned api -∗ directory_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p arg w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.
End Directory.

Section Introspection.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable aliases : alias_model W O E.
  Variable strings : buffer_model W O loc E.
  Variable inspect : W -> O -> function_info O loc.

  Lemma wp_alias client api :
    fntbl_entry client (impl_client_alias api) -∗
    alias_api runtime receiver owned aliases api -∗ alias_api runtime receiver owned aliases client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p q] args w) "Hp Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" $! (p,q) args w with "Hp Hw").
  Qed.

  Lemma wp_reuse_tuple client api p q src arg w :
    (forall x first, allocate aliases w (Returned x) first ->
       exists items, tuple_items aliases first arg = Some items) ->
    fntbl_entry client (impl_client_alias api) -∗
    alias_api runtime receiver owned aliases api -∗ receiver p src -∗
    receiver q arg -∗ runtime w None -∗
    run (alias_entry owned client) (p,q) (λ out, receiver p src ∗ receiver q arg ∗ ∃ after,
      ⌜create_alias aliases src arg w out after⌝ ∗ runtime after (pending_error out) ∗
      ⌜match out with
       | Returned x => exists state, alias_at aliases after x = Some state /\ origin state = src /\
                         arguments state = arg /\ parameters state = None
       | Raised _ => True
       end⌝).
  Proof.
    iIntros (Htuple) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_alias with "Hfn Hapi") as "Hclient".
    iApply (known_tuple _ _ _ _ _ _ _ _ _ Htuple with "Hclient Hp Hq Hw").
  Qed.

  Lemma wp_func_name client api :
    fntbl_entry client (impl_client_func_name api) -∗
    name_api runtime receiver strings inspect api -∗ name_api runtime receiver strings inspect client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_func_desc client api :
    fntbl_entry client (impl_client_func_desc api) -∗
    desc_api runtime receiver inspect api -∗ desc_api runtime receiver inspect client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w err) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_desc_first client api p x w err :
    fntbl_entry client (impl_client_desc_first api) -∗
    desc_api runtime receiver inspect api -∗ receiver p x -∗ runtime w err -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v u8 = Some (hd 0 (diagnostic_suffix (inspect w x)))⌝ ∗
      receiver p x ∗ runtime w err }}.
  Proof.
    iIntros "Hfn #Hapi Hp Hw".
    iApply (wp_unary with "Hfn"). iIntros (arg blocks Harg) "Harg".
    rewrite /subst_stmt /subst_l /subst /LValue /=.
    wps_bind. wp_bind. iApply wp_operand.
    iApply (wp_call_pointer _ _ _ _ Harg with "Harg"). iIntros "Harg".
    iApply (wp_wand with "(Hapi Hp Hw)"). iIntros (v) "[Hp Hread]".
    iDestruct "Hread" as (k) "Hread".
    iDestruct (read_first with "Hread") as (b frac [Hv Hfirst]) "[Hb Hclose]".
    iApply (wp_cast_loc _ _ k); first done. iNext.
    iApply (wp_deref with "Hb"); [by right|exact Hv|by apply has_layout_loc_1|done|].
    iNext. iIntros (st) "Hb".
    have Hbyte : val_to_Z [MByte b None] u8 = Some (byte_val b) by done.
    rewrite (mem_cast_id_int _ _ _ Hbyte). iApply wps_return.
    iSplitL "Harg"; first by iApply (forget_pointer with "Harg").
    iFrame "Hp". iSplit; first by rewrite -Hfirst. iApply ("Hclose" with "Hb").
  Qed.
End Introspection.
