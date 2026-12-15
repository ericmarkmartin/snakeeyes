From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout BufferExports BufferAccess.
From SnakeEyes.Iris Require Import BufferAccess.
From SnakeEyes.CAPI Require Import Unary Binary Reference BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReleaseCode Release BufferCode BufferMethods
  BufferStorage BufferReleaseFrame.

Local Open Scope string_scope.

Section Release.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable locate : K -> addr.

  Local Notation held := (active (view_fields address start auxiliary) ticket).

  Definition release_methods : iProp Σ :=
    (□ ∀ p i w err, held p i -∗ runtime w err -∗
      buffer_loan (address (provider i)) "bf_releasebuffer"
        (locate <$> release_slot m w (provider i)) (held p i ∗ runtime w err))%I.

  (* No release hook. The exporter returns the remaining five words
     and trades the registration for its existing strong reference. *)
  Definition retire_without_hook : iProp Σ :=
    (□ ∀ p i w err, ⌜release_slot m w (provider i) = None⌝ -∗
      auxiliary p i -∗ ticket (ticket_id i) (registration i) -∗ runtime w err ={⊤}=∗
      view_suffix p ∗ owned (address (provider i)) (provider i) ∗ runtime w err)%I.

  Definition unregistered p (i : issued T O B) w err : iProp Σ :=
    (release_space p ∗ owned (address (provider i)) (provider i) ∗ runtime w err)%I.

  (* When a callback is present it runs with the active ticket.
     Even if it changes the metadata, the descriptor must remain
     writable and the reference must remain available for Py_DECREF. *)
  Definition release_calls : iProp Σ :=
    (□ ∀ p i k w err, ⌜release_slot m w (provider i) = Some k⌝ -∗
      held p i -∗ runtime w err -∗
      WP call_pair (fn_loc (locate k)) (address (provider i)) p
        {{ _, ∃ mid, ⌜release_effect m k i err w mid⌝ ∗ unregistered p i mid err }})%I.

  Definition drop_owner (dec : loc) : iProp Σ :=
    (□ ∀ h o w err, ⌜h.2 <> 0⌝ -∗ owned h o -∗ runtime w err -∗
      WP call_ptr dec h {{ _, ∃ after, ⌜release_owner m o err w after⌝ ∗ runtime after err }})%I.

  Definition release_dependencies dec ty : iProp Σ :=
    (fntbl_entry ty impl_Py_TYPE ∗ release_methods ∗ retire_without_hook ∗
       release_calls ∗ drop_owner dec)%I.

  Lemma drop_owner_counts dec check dealloc :
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    release_counts runtime owned (release_owner m) dealloc -∗ drop_owner dec.
  Proof.
    iIntros "#Hdec #Hcheck #Hcounts !>" (h o w err Hnz) "Howned Hw".
    iApply (release_nonnull with "Hdec Hcheck"). by iApply ("Hcounts" with "[] Howned Hw").
  Qed.

  Lemma retire_export_without_hook p i w err :
    release_slot m w (provider i) = None ->
    retire_without_hook -∗ held p i -∗ runtime w err ={⊤}=∗ unregistered p i w err.
  Proof.
    iIntros (Hnone) "#Hretire [Hview Hticket] Hw".
    iDestruct "Hview" as "(#Hp & Hlen & _ & Hobj & Hbuf & Hsize & Hro & Hdim & Haux)".
    iMod ("Hretire" $! p i w err with "[] Haux Hticket Hw") as "(Htail & Howned & Hw)"; first done.
    iModIntro. iFrame "Howned Hw".
    by iApply (recover_space with "Hp Hbuf Hobj Hlen Hsize Hro Hdim Htail").
  Qed.

  Local Definition after_hook p i err w : iProp Σ :=
    (∃ mid, ⌜release_hook m i err w mid⌝ ∗ unregistered p i mid err)%I.

  Lemma wp_release_callback p i w err :
    release_calls -∗ retire_without_hook -∗ held p i -∗ runtime w err -∗
    match locate <$> release_slot m w (provider i) with
    | Some f => WP call_pair (fn_loc f) (address (provider i)) p {{ _, after_hook p i err w }}
    | None => |={⊤}=> after_hook p i err w
    end.
  Proof.
    iIntros "#Hcalls #Hretire Hview Hw". rewrite /after_hook /release_hook.
    destruct (release_slot m w (provider i)) as [k|] eqn:Hslot.
    - by iApply ("Hcalls" $! p i k w err with "[] Hview Hw").
    - iMod (retire_export_without_hook p i w err Hslot with "Hretire Hview Hw") as "H".
      iModIntro. iExists w. by iFrame.
  Qed.

  Theorem wp_PyBuffer_Release api dec ty :
    fntbl_entry api (impl_PyBuffer_Release dec ty) -∗
    release_dependencies dec ty -∗ release_api m runtime address start auxiliary ticket api.
  Proof.
    iIntros "#Hapi (#Htype & #Hmethods & #Hretire & #Hcalls & #Hdrop) !>" (p i w err) "Hactive Hw".
    iAssert (loc_in_bounds (address (provider i)) 0) as "#Howner".
    { iApply (owner_bounds with "(Hmethods Hactive Hw)"). }
    iDestruct "Hactive" as "[(#Hp & Hlen & %Hnz & Hobj & Hrest) Hticket]".
    iApply (wp_release_owned with "Hapi Hp Howner Hobj").
    iIntros (a b c Ha Hc) "Ha Hb Hc Hobj".
    iAssert (held p i) with "[Hlen Hobj Hrest Hticket]" as "Hactive".
    { iFrame "Hticket Hp Hlen Hobj Hrest". done. }
    iApply (wps_select_release _ _ _ _ _ _ _ _ _ (after_hook p i err w) _ Ha Hc
       with "Htype Ha Hb Hc (Hmethods Hactive Hw) []").
    - iIntros "[Hactive Hw]". by iApply (wp_release_callback with "Hcalls Hretire Hactive Hw").
    - iIntros "Ha Hb Hc Hafter". iDestruct "Hafter" as (mid Hhook) "(Hspace & Howned & Hw)".
      iApply (wps_drop_owner _ _ _ _ _ _ _ _ Ha Hc with "Ha Hb Hc Hspace").
      iIntros "Hclear".
      iApply (wp_wand with "(Hdrop [] Howned Hw)"); first done.
      iIntros (v) "H". iDestruct "H" as (after Hdrop) "Hw".
      iFrame "Hclear". iExists after. iFrame. iPureIntro. by exists mid.
  Qed.
End Release.
