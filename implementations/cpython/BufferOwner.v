From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Ownership BufferAccess.
From SnakeEyes.CAPI Require Import BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCode Release ReleaseCounts
  BufferCode BufferMethods BufferRelease.

(* Narrow an arbitrary descriptor protocol to exports from a designated
   owner. Source selection, release and physical layout stay unchanged. *)
Section Owner.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable locate : K -> addr.
  Variable x : O.

  Definition pinned_ticket t v := (⌜exporter v = x⌝ ∗ ticket t v)%I.
  Definition pinned_reference h y := (⌜y = x⌝ ∗ owned h y)%I.

  Lemma pin_methods :
    release_methods m runtime address start auxiliary ticket locate -∗
    release_methods m runtime address start auxiliary pinned_ticket locate.
  Proof.
    iIntros "#Hmethods !>" (p i w err) "[Hfields [%Hx Hticket]] Hw".
    iDestruct ("Hmethods" $! p i w err with "[$Hfields $Hticket] Hw") as
      (ty table) "[Hentry Hclose]".
    iExists ty, table. iFrame "Hentry". iIntros "Hentry".
    iDestruct ("Hclose" with "Hentry") as "[[Hfields Hticket] Hw]".
    by iFrame.
  Qed.

  Lemma pin_retirement :
    retire_without_hook m runtime owned address auxiliary ticket -∗
    retire_without_hook m runtime pinned_reference address auxiliary pinned_ticket.
  Proof.
    iIntros "#Hretire !>" (p i w err Hnone) "Haux [%Hx Hticket] Hw".
    iMod ("Hretire" $! p i w err with "[//] Haux Hticket Hw") as "(Htail & Howner & Hw)".
    iModIntro. by iFrame.
  Qed.

  Lemma pin_calls :
    release_calls m runtime owned address start auxiliary ticket locate -∗
    release_calls m runtime pinned_reference address start auxiliary pinned_ticket locate.
  Proof.
    iIntros "#Hcalls !>" (p i k w err Hslot) "[Hfields [%Hx Hticket]] Hw".
    iApply (wp_wand with "(Hcalls [//] [$Hfields $Hticket] Hw)").
    iIntros (v) "Hpost". iDestruct "Hpost" as (mid Hpost) "(Hspace & Howner & Hw)".
    iExists mid. by iFrame.
  Qed.
End Owner.

Section Root.
  Context {B K T E : Type} `{Countable Id, !objectsG Σ Id, !refinedcG Σ}.
  Variable m : access_model (object_heap Id) Id B K T E.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable state : object_heap Id -> option E -> iProp Σ.
  Variable x : Id.

  (* A caller-held root rules out the last-reference branch even when
     the graph has no incoming edges and no unrepresented owners. *)
  Lemma drop_pinned_owner dec check dealloc :
    release_owner m = released outside (λ _ _ _ _, False) ->
    (∀ w err, state w err -∗ root γ x) ->
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    drop_owner m (release_runtime γ ptr outside state)
      (pinned_reference (counted_owned γ ptr) x) dec.
  Proof.
    iIntros (Hrelease Hkeep). iIntros "#Hdec #Hcheck !>" (h y w err _) "[-> Howner] Hw".
    iApply (release_nonnull with "Hdec Hcheck"). rewrite Hrelease.
    iApply (counted_release_one γ ptr outside state (λ _ _ _ _, False)
      dealloc h x w err with "[] Howner Hw").
    iIntros (roots o _ Hnone _) "Hstore _ Hstate _".
    iDestruct (Hkeep with "Hstate") as "Hroot".
    iDestruct (root_present with "Hstore Hroot") as %Hin. contradiction.
  Qed.
End Root.
