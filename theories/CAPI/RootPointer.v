From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects RepeatCall.
From SnakeEyes.Iris Require Import Contract Reference Ownership GraphHandles OptionalObject Temporary.
From SnakeEyes.CAPI Require Import Reference HandleTable HandleDrop.

Section Transport.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {W E : Type}.
  Variable γ : object_names.
  Variable tab : table Id.
  Local Notation recv := (at_pointer tab (root γ)).
  Local Notation owns := (at_pointer tab (testable γ tab)).
  Local Notation ptr := (address tab).

  (* The foreign body can return the permission for a C truth test on
     a fresh result. Neither object identity nor graph liveness by
     itself supplies that permission. Null requires no allocation. *)
  Definition checked (v : val) :=
    (∀ p, ⌜val_to_loc v = Some p ∧ p.2 ≠ 0⌝ -∗ wp_if_precond p)%I.

  Lemma attach_check obj v :
    optional_ref recv obj v -∗ checked v -∗ optional_ref owns obj v.
  Proof.
    destruct obj as [x|]; last by iIntros "$ _".
    iDestruct 1 as (p Hp) "[-> Hx]". iIntros "H".
    iExists (ptr x). iFrame "Hx". iSplit; first done.
    iSplit; first done. by iApply "H".
  Qed.

  Lemma testable_loan : ⊢ object_loan recv owns wp_if_precond.
  Proof.
    iIntros "!>" (p x) "[-> [Hx Ht]]".
    have Hperm : Persistent (wp_if_precond (ptr x)).
    { unfold wp_if_precond. destruct (ptr x).1; apply _. }
    iDestruct "Ht" as "#Ht". iFrame "Hx #". iSplit; first done.
    iIntros "[$ $]".
  Qed.

  Variable state : W -> option E -> iProp Σ.
  Variable live : W -> Id -> Prop.
  Local Notation same := (@eq (option Id)).
  Local Notation obj_addr := (λ _ : W, @id Id).
  Local Notation c_addr := (λ _ : W, ptr).

  Lemma borrowed_iff w obj v :
    borrowed live c_addr w obj v <->
    val_to_loc v = Some (location tab obj) ∧ current_borrow same live obj_addr w obj obj.
  Proof.
    destruct obj as [x|]; simpl; last tauto.
    have Hnz := nonnull tab x. tauto.
  Qed.

  Definition promotes (fn : loc) : iProp Σ :=
    (□ ∀ v obj Φ, ⌜val_to_loc v = Some (location tab obj)⌝ -∗
      run (graph_pin γ) obj Φ -∗ WP Call (Val fn) [Val v] {{ r,
        ∃ y, ⌜val_to_loc r = Some (location tab y)⌝ ∗ checked r ∗ Φ y }})%I.

  Theorem promotion_api fn :
    promote_spec state same (graph_handle γ) live obj_addr (graph_pin γ) -∗
    promotes fn -∗ xnewref_spec state owns live c_addr fn.
  Proof.
    iIntros "#Hapi #Hfn !>" (v obj w err Hb) "Hw".
    apply borrowed_iff in Hb as [Hv Hb].
    iPoseProof ("Hapi" $! obj obj w err with "[//] Hw") as "H".
    iPoseProof ("Hfn" $! v obj _ with "[//] H") as "H".
    iApply (wp_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (y Hr) "(Htest & Href & Hw)".
    iAssert (graph_reference γ obj y) with "[Href]" as "Href"; first done.
    iEval (rewrite reference_exact) in "Href". iDestruct "Href" as "[-> Hx]".
    iFrame "Hw". iSplit; first by iPureIntro; congruence.
    iApply (attach_check with "[Hx] Htest").
    destruct obj as [x|]; last done. iExists (ptr x).
    iSplit; first by iPureIntro; split; [done|apply nonnull]. by iFrame.
  Qed.

  Theorem drop_api fn :
    release_spec state same (graph_handle γ) no_change (graph_drop γ) -∗
    drops γ tab fn -∗ decref_spec state owns no_change fn.
  Proof.
    iIntros "#Hapi #Hfn !>" (v obj w err) "Href Hw".
    iAssert (⌜val_to_loc v = Some (location tab obj)⌝ ∗ graph_reference γ obj obj)%I
      with "[Href]" as "[%Hv Href]".
    { rewrite reference_exact. destruct obj as [x|]; last by iFrame.
      iDestruct "Href" as (p [Hp _]) "[-> [Hx _]]". by iFrame. }
    iApply ("Hfn" $! v obj
      (λ _, ∃ after, ⌜drop_effect no_change obj err w after⌝ ∗ state after err)%I with "[//]").
    by iApply ("Hapi" with "Href Hw").
  Qed.
End Transport.
