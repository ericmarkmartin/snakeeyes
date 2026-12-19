From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception Errors ExceptionFields
  CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Contract Ownership Argument Loan OperatorPhase
  CountedTransition RegisteredReply RegisteredRoots RegisteredContext
  Realization RealizeHint RealizePublication ExceptionFields.

(* One receiver and one visible context slot. A handle to the receiver
   borrows a root. The argument to SetContext contributes a distinct
   occurrence whenever non-null. All other protected fields are framed. *)
Section Field.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Local Notation src := (owner site).
  Local Notation get := (linked m ContextLink).
  Definition context w := get w src.
  Local Notation current := (storage γ η site context).
  Local Notation held := (accepted_ref (root γ)).
  Local Notation field := (Link ContextLink).
  Local Notation instance w := (instance_of (view m) w src).
  Definition visible w err := (∃ rs,current w rs err)%I.
  Definition receiver p x := (⌜p = src ∧ x = src⌝ ∗ root γ x)%I.
  Definition reference value v := (⌜v = value⌝ ∗ held value)%I.
  Definition identifies := ∀ w e,instance w = Some e -> e = src.

  Definition read := getter γ η site context.

  Lemma get_ok :
    identifies -> ⊢ getter_spec m visible receiver reference field read.
  Proof.
    intros Hid. iIntros "!>" (p x e w err Hx) "[%Hp Hr] H".
    destruct Hp as [-> ->]. specialize (Hid w e Hx). subst e.
    iDestruct "H" as (rs) "Hw".
    iPoseProof (run_getter γ η site context w rs err with "Hw") as "H".
    iApply (run_wand read with "H").
    iIntros (v) "(-> & Hx & Hw)". iSplitL "Hr"; first by iFrame.
    iSplitL "Hx"; first by iFrame. by iExists _.
  Qed.

  Variable write : W -> option Id -> W.
  Variable drop : binding Σ Id unit.

  Definition commits := ∀ w value,instance w = Some src ->
    commit m field src value w (write w value).

  (* The old value's release sees the replacement. The relation may
     install another value, subject to exchanging the roots and edges
     again. Both indicator and ordinary obligations must be returned. *)
  Definition release_spec :=
    (□ ∀ w rs err x,root γ x -∗ current w (register rs (Some x)) err -∗
      run drop x (λ _,∃ t,⌜release_field m err x w t⌝ ∗ current t rs err))%I.

  Definition finish := optional_binding drop identity_binding.
  Definition setter := loan_binding (swap γ η site context write) finish.

  Lemma realize_setter : realizable drop -> realizable setter.
  Proof.
    intros Hdrop. apply realize_loan; first apply realize_swap.
    by apply realize_optional_binding; last apply realize_identity.
  Qed.

  Lemma finish_ok w rs err old :
    release_spec -∗ held old -∗ current w (register rs old) err -∗
    run finish old (λ _,∃ t,⌜clear_effect (release_field m err) old w t⌝ ∗
      current t rs err)%I.
  Proof.
    iIntros "#Hrelease Hx Hw". destruct old as [x|].
    - by iApply ("Hrelease" $! w rs err x with "Hx Hw").
    - iExists w. by iFrame.
  Qed.

  (* The exact counted rule keeps the publication and release stages
     separate, so callers can also establish stronger postconditions. *)
  Theorem set_counted w rs err new :
    context (write w new) = new ->
    release_spec -∗ held new -∗ current w (register rs new) err -∗
    run setter (src,new) (λ _,∃ t,
      ⌜clear_effect (release_field m err) (context w) (write w new) t⌝ ∗
      current t rs err)%I.
  Proof.
    iIntros (Hnew) "Hrelease Hnew Hw".
    iPoseProof (run_swap γ η site context write w rs err new Hnew with "Hw Hnew") as "H".
    iApply (run_wand (swap γ η site context write) with "H").
    iIntros (v) "(-> & Hx & Hw)".
    by iApply (finish_ok with "Hrelease Hx Hw").
  Qed.

  Theorem set_ok :
    identifies -> commits ->
    release_spec -∗ set_link_spec m visible receiver reference ContextLink setter.
  Proof.
    intros Hid Hcommit. iIntros "#Hrelease !>" (p v x e value w err Hx)
      "[%Hp Hr] [-> Hv] H".
    destruct Hp as [-> ->]. specialize (Hid w e Hx). subst e.
    iDestruct "H" as (rs) "[Hw Hd]".
    iDestruct (registered_extra γ _ η w rs err value with "Hw Hv") as %Heq.
    specialize (Hcommit w value Hx).
    have Hvalue : context (write w value) = value := proj1 (proj2 Hcommit).
    remember (without_root rs value) as base eqn:Hbase. clear Hbase. subst rs.
    iPoseProof (set_counted w base err value Hvalue
      with "Hrelease Hv [Hw Hd]") as "H"; first by iFrame.
    iApply (run_wand setter with "H"). iIntros (_) "H".
    iDestruct "H" as (t Hrelease) "Hw".
    iSplitL "Hr"; first by iFrame. iExists t. iSplit.
    - iPureIntro. by exists (write w value).
    - by iExists _.
  Qed.
End Field.
