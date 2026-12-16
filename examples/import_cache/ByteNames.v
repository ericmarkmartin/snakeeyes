From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs StatefulDecode
  Mutation Names Modules ImportCache CacheInsertion CacheBytes.
From SnakeEyes.Iris Require Import Reference.
From SnakeEyes.CAPI Require Import Binding Reference AsciiConversion ObjectCall ImportCache.
From SnakeEyes.Examples.ImportCache Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable client api : loc.
  Local Notation ops := (module_ops m).
  Local Notation codec := (codec_ops ops).
  Local Notation release := (release_value ops).

  Definition service (strong : bool) :=
    if strong then
      (fntbl_entry client (impl_client_add_ref api) ∗ ref_api m runtime owned api)%I
    else (fntbl_entry client (impl_client_add_bytes api) ∗ bytes_api m runtime live address api)%I.

  Definition reply (strong : bool) out last v :=
    if strong then new_ref_result runtime owned out last v
    else (⌜current_borrow pointer_value live address last
      (encode_result (@Some O) None out).1 v⌝ ∗ runtime last (pending out))%I.

  Lemma wp_named strong arg bytes w :
    service strong -∗ name arg bytes -∗ runtime w None -∗
    WP from_bytes client arg {{ v, name arg bytes ∗
      ∃ out last, ⌜add_bytes m strong bytes w out last⌝ ∗ reply strong out last v }}.
  Proof.
    destruct strong; iIntros "[Hfn Hapi] Hname Hw".
    - iPoseProof (wp_add_ref m runtime owned client api with "Hfn Hapi") as "Hcall".
      iEval (rewrite /ref_api /Iris.ImportCache.ref_spec -object_call_equiv) in "Hcall".
      by iApply ("Hcall" with "Hname Hw").
    - iPoseProof (wp_add_bytes m runtime live address client api with "Hfn Hapi") as "Hcall".
      by iApply ("Hcall" with "[//] Hname Hw").
  Qed.

  Lemma wp_failed strong arg bytes w (Q : E -> W -> Prop) :
    (∀ out last, add_bytes m strong bytes w out last -> ∃ e, out = Raised e ∧ Q e last) ->
    service strong -∗ name arg bytes -∗ runtime w None -∗
    WP from_bytes client arg {{ v, name arg bytes ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e last, ⌜Q e last⌝ ∗ runtime last (Some e) }}.
  Proof.
    iIntros (Hbad) "Hentry Hname Hw".
    iPoseProof (wp_named strong arg bytes w with "Hentry Hname Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
    iDestruct "H" as (out last Hrun) "Hv".
    destruct (Hbad _ _ Hrun) as (e & -> & Hpost).
    destruct strong; iDestruct "Hv" as "[$ Hw]"; iExists e,last; by iFrame.
  Qed.

  (* The strict condition is attached to the starting world. Failure
     is precisely the decoding failure and there is no name to drop. *)
  Theorem wp_malformed strong arg bytes w :
    strict_handler codec w UTF8 None -> parse U8 Native false bytes = None ->
    service strong -∗ name arg bytes -∗ runtime w None -∗
    WP from_bytes client arg {{ v, name arg bytes ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e last, ⌜decode_call codec UTF8 None bytes w (Raised e) last⌝ ∗
        runtime last (Some e) }}.
  Proof.
    intros Hstrict Hbad.
    apply (wp_failed strong arg bytes w
      (λ e last, decode_call codec UTF8 None bytes w (Raised e) last)).
    intros out last. by apply invalid_name.
  Qed.

  Theorem wp_rejected strong arg bytes key old obj w before found ready created failed_at e :
    effect_at (decode_call codec UTF8 None bytes) w (Returned key) before ->
    effect_at (probe m (table m before) key) before (Returned (Some old)) found ->
    modules ops found old = None ->
    (∀ last, release old None found last ↔ last = ready) ->
    effect_at (new_named ops key) ready (Returned obj) created ->
    effect_at (write_call (writes (names ops)) ItemWrite (table m before) key (Some obj))
      created (Raised e) failed_at ->
    service strong -∗ name arg bytes -∗ runtime w None -∗
    WP from_bytes client arg {{ v, name arg bytes ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ dropped last, ⌜release obj (Some e) failed_at dropped ∧ release key (Some e) dropped last⌝ ∗
        runtime last (Some e) }}.
  Proof.
    iIntros (Hdec Hget Hold Hdiscard Hnew Hwrite) "Hentry Hname Hw".
    iPoseProof (wp_named strong arg bytes w with "Hentry Hname Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
    iDestruct "H" as (out last Hrun) "Hv".
    apply (assignment_failed m strong bytes key old obj w before found ready created failed_at
      e out last Hdec Hget Hold Hdiscard Hnew Hwrite) in Hrun as [-> (dropped & Hd & Hkey)].
    destruct strong; iDestruct "Hv" as "[$ Hw]"; iExists dropped,last; by iFrame.
  Qed.

  (* A replacement handler can produce a usable decoded name even
     for a malformed byte string. The chosen name controls the call. *)
  Theorem wp_decoded strong arg bytes key w before answer built last :
    effect_at (decode_call codec UTF8 None bytes) w (Returned key) before ->
    effect_at (by_name m strong key) before answer built ->
    (∀ after, release key (pending answer) built after ↔ after = last) ->
    service strong -∗ name arg bytes -∗ runtime w None -∗
    WP from_bytes client arg {{ v, name arg bytes ∗ reply strong answer last v }}.
  Proof.
    iIntros (Hdec Hcall Hdrop) "Hentry Hname Hw".
    iPoseProof (wp_named strong arg bytes w with "Hentry Hname Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
    iDestruct "H" as (out done Hrun) "Hv".
    by apply (byte_name_at m strong bytes w key before answer built last
      Hdec Hcall Hdrop) in Hrun as [-> ->].
  Qed.
End Clients.
