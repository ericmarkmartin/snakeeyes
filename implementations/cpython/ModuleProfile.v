From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Modules.
From SnakeEyes.CAPI Require Import Binding Modules.
From SnakeEyes.Examples.Modules Require Import Code.
From SnakeEyes.CPython Require Import CheckedField ModuleCode ModuleFields ModuleRead ModuleApi.

Section Profile.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : module_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable registered : O -> option (module_data O loc).
  Variable locate : O -> loc.
  Variable check : field_check.

  Definition module_runtime w err :=
    (⌜(∀ x, modules model w x = registered x) ∧
      (∀ x d, registered x = Some d -> live w (namespace_dict d) ∧
        address w (namespace_dict d) = locate (namespace_dict d))⌝ ∗ runtime w err)%I.

  Definition private_cell h which (d : module_data O loc) :=
    (∃ p, ⌜pointer_value (val_of_loc p) (module_ptr which d)⌝ ∗
      module_word h (private_field which) p)%I.

  (* A registered, initialized module owns a reference to its dictionary.
     Its two private pointer fields can independently hold NULL. *)
  Definition module_receiver h x :=
    (borrow h x ∗ field_class check h true ∗
     ∃ d, ⌜registered x = Some d⌝ ∗ ⌜(locate (namespace_dict d)).2 ≠ 0⌝ ∗
       namespace_cell h (locate (namespace_dict d)) ∗
       private_cell h DefinitionPtr d ∗ private_cell h StatePtr d)%I.

  Lemma profile_dictionary :
    ⊢ dictionary_access model module_runtime module_receiver live address check.
  Proof.
    iIntros "!>" (h x w d err Hd) "(Hborrow & Hclass & Hfields) [%Hw Hw]".
    iDestruct "Hfields" as (d' Hd' Hnz) "(Hdict & Hdef & Hstate)".
    rewrite (proj1 Hw x) Hd' in Hd. injection Hd as ->.
    iExists (locate (namespace_dict d)). iSplit.
    { iPureIntro. destruct (proj2 Hw x d Hd') as [Hlive Hloc].
      rewrite /Reference.borrowed val_to_of_loc Hloc. done. }
    iFrame "Hclass Hdict". iIntros "Hclass Hdict". iSplitL "Hborrow Hclass Hdict Hdef Hstate".
    - iFrame "Hborrow Hclass". iExists d. by iFrame.
    - by iFrame.
  Qed.

  Lemma profile_private which :
    ⊢ private_access model module_runtime module_receiver check which.
  Proof.
    iIntros "!>" (h x w d err Hd) "(Hborrow & Hclass & Hfields) [%Hw Hw]".
    iDestruct "Hfields" as (d' Hd' Hnz) "(Hdict & Hdef & Hstate)".
    rewrite (proj1 Hw x) Hd' in Hd. injection Hd as ->.
    destruct which; [iDestruct "Hdef" as (p Hp) "Hcell"|iDestruct "Hstate" as (p Hp) "Hcell"].
    all: iExists p; iFrame "Hclass Hcell"; iSplit; first done.
    all: iIntros "Hclass Hcell"; iSplitR "Hw"; last by iFrame.
    all: iFrame "Hborrow Hclass"; iExists d; iFrame "Hdict"; do 2 (iSplit; first done).
    - iFrame "Hstate". iExists p. by iFrame.
    - iFrame "Hdef". iExists p. by iFrame.
  Qed.

  Theorem wp_profile_dictionary client api file bad reader :
    fntbl_entry client (impl_client_module_dict api) -∗
    fntbl_entry api (module_dict_impl check file bad reader) -∗
    field_checks check -∗ fntbl_entry reader impl__PyModule_GetDict -∗
    module_dict_spec model module_runtime module_receiver live address client.
  Proof.
    iIntros "Hclient Hapi Hchecks Hreader".
    iApply (wp_module_dict_client with "Hclient Hapi Hchecks Hreader []"). iApply profile_dictionary.
  Qed.

  Theorem wp_profile_private which client api bad reader :
    fntbl_entry client (match which with
      | DefinitionPtr => impl_client_module_def api
      | StatePtr => impl_client_module_state api end) -∗
    fntbl_entry api (private_impl which check bad reader) -∗
    field_checks check -∗ fntbl_entry reader (private_reader which) -∗
    private_ptr_spec model module_runtime module_receiver which client.
  Proof.
    iIntros "Hclient Hapi Hchecks Hreader".
    iApply (wp_module_private_client with "Hclient Hapi Hchecks Hreader []"). iApply profile_private.
  Qed.
End Profile.
