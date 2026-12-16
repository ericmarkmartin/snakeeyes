From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Modules Names Mutation Weakrefs
  Codecs ImportCache CacheInsertion CacheWeakReplay.
From SnakeEyes.CAPI Require Import Unary Reference Exception ObjectCall AsciiConversion
  OptionalObject ImportCache.
From SnakeEyes.Examples.ImportCache Require Import Code Proof.

Section Replacement.
  Context `{!refinedcG Σ} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable exception_type : W -> E -> loc.
  Local Notation ops := (module_ops m).
  Local Notation release := (release_value ops).
  Variable key old obj : O.
  Variable before found ready created written : W.
  Hypothesis Hread :
    effect_at (probe m (table m before) key) before (Returned (Some old)) found.
  Hypothesis Hnonmodule : modules ops found old = None.
  Hypothesis Hdiscard : ∀ last, release old None found last ↔ last = ready.
  Hypothesis Hcreate : effect_at (new_named ops key) ready (Returned obj) created.
  (* Assignment may evict the new module again, for instance during
     finalization of the displaced object. *)
  Hypothesis Hwrite :
    effect_at (write_call (writes (names ops)) ItemWrite (table m before) key (Some obj))
      created (Returned tt) written.

  Let Hadded := replaced_at m key old obj before found ready created written
    Hread Hnonmodule Hdiscard Hcreate Hwrite.

  (* The byte-name API that returns a strong reference needs no
     independent keeper once the mapping has evicted the result. *)
  Theorem wp_strong client api arg bytes start after :
    effect_at (decode_call (codec_ops ops) UTF8 None bytes) start (Returned key) before ->
    (∀ last, release key None written last ↔ last = after) ->
    fntbl_entry client (impl_client_add_ref api) -∗ ref_api m runtime owned api -∗
    name arg bytes -∗ runtime start None -∗
    WP from_bytes client arg {{ v, name arg bytes ∗ optional_ref owned (Some obj) v ∗
      runtime after None }}.
  Proof.
    iIntros (Hdecode Hd) "Hfn Hapi Harg Hw".
    iPoseProof (wp_add_ref m runtime owned client api with "Hfn Hapi") as "Hcall".
    iEval (rewrite /ref_api /Iris.ImportCache.ref_spec -object_call_equiv) in "Hcall".
    iApply (wp_wand with "(Hcall Harg Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out final Hrun) "Hw".
    apply (byte_name_at m true bytes start key before _ written after Hdecode Hadded Hd)
      in Hrun as [-> ->]. done.
  Qed.

  Variable client get check add promote ptr : loc.
  Definition services :=
    (fntbl_entry client (impl_client_get_or_add check add get promote) ∗
     get_api m runtime receiver owned get ∗ occurred_spec runtime exception_type check ∗
     add_api m runtime receiver live address add ∗
     xnewref_spec runtime owned live address promote ∗ test_objects owned ∗
     test_indicator runtime exception_type)%I.

  Variable start made seen closed : W.
  Variable ref : O.
  Hypothesis Hmiss : effect_at (get_module m key) start (Returned None) before.
  Hypothesis Hweak :
    effect_at (make_weak (weak_ops m) WeakRef obj None) written (Returned ref) made.
  Hypothesis Hdrop : ∀ last, release obj None made last ↔ last = seen.
  Hypothesis Hclose : ∀ last, release ref None seen last ↔ last = closed.

  Lemma wp_handoff target :
    weak_view (weak_ops m) seen ref = Some (WeakEntry WeakRef target None) ->
    services -∗ receiver ptr key -∗ runtime start None -∗
    WP call_ptr client ptr {{ v, receiver ptr key ∗
      object_post runtime owned (handoff m obj target closed) v }}.
  Proof.
    iIntros (Htarget) "(Hfn & Hget & Hcheck & Hadd & Hpromote & Htest & Hind) Hp Hw".
    iPoseProof (wp_get_or_add m runtime receiver owned live address exception_type
      client get check add promote ptr key start
      with "Hfn Hget Hcheck Hadd Hpromote Htest Hind Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hrun) "Hw". iExists out,after. iFrame.
    iPureIntro. apply (fallback_at _ _ _ _ _ _ Hmiss) in Hrun.
    by apply (add_at m key obj ref before written made seen target closed _ _
      Hadded Hweak Hdrop Htarget Hclose) in Hrun.
  Qed.

  Theorem wp_evicted :
    weak_view (weak_ops m) seen ref = Some (WeakEntry WeakRef None None) ->
    services -∗ receiver ptr key -∗ runtime start None -∗
    WP call_ptr client ptr {{ v, receiver ptr key ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, ⌜unretained m closed e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Htarget) "Hsvc Hp Hw".
    iPoseProof (wp_handoff _ Htarget with "Hsvc Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after (e & -> & Hfail)) "[$ Hw]".
    iExists e,after. by iFrame.
  Qed.

  Theorem wp_kept :
    weak_view (weak_ops m) seen ref = Some (WeakEntry WeakRef (Some obj) None) ->
    services -∗ receiver ptr key -∗ runtime start None -∗
    WP call_ptr client ptr {{ v, receiver ptr key ∗ optional_ref owned (Some obj) v ∗
      ∃ after, ⌜release obj None closed after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Htarget) "Hsvc Hp Hw".
    iPoseProof (wp_handoff _ Htarget with "Hsvc Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after (_ & -> & Hd)) "[$ Hw]".
    iExists after. by iFrame.
  Qed.
End Replacement.
