From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dispatch Number PreparedSlot.
From SnakeEyes.CAPI Require Import Unary Status Number.
From SnakeEyes.CPython Require Import SizeDispatch HashFailure TypeDictionary HashDispatch.

Section Hash.
  Context `{!refinedcG Σ}.
  Context {W O S E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable lookup : W -> O -> option S.
  Variable ready : W -> O -> bool.
  Variable prepare : O -> effect W unit E.
  Variable missing : O -> W -> E -> W -> Prop.
  Local Notation answer := (hash_value (max_int ssize_t)).
  Variable invoke : S -> O -> effect W answer E.
  Variable locate : S -> addr.
  Variable describes : W -> O -> loc -> Prop.
  Variable env : hash_env.

  (* A type's readiness and dictionary are inspected only on the first
     miss. A present slot needs neither extra memory nor a ready type. *)
  Definition hash_fields p x w t : iProp Σ :=
    (object_type p t ∗ hash_word t (locate <$> lookup w x) ∗
      if lookup w x is Some _ then emp else ready_fields (hash_dict env) t (ready w x))%I.

  Definition hash_access : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
       ∃ t, ⌜describes w x t⌝ ∗ hash_fields p x w t ∗
         (hash_fields p x w t -∗ receiver p x ∗ runtime w None))%I.

  (* The saved type t is reused after an effectful PyType_Ready. The new
     world determines the slot observed on that same type. *)
  Definition hash_prepare_post p x w t v : iProp Σ :=
    (∃ out after, ⌜prepare x w out after⌝ ∗
       ⌜val_to_Z v i32 = Some (encode_result status_code (-1) out).1⌝ ∗
       match out with
       | Raised e => receiver p x ∗ runtime after (Some e)
       | Returned _ =>
           hash_word t (locate <$> lookup after x) ∗
           (hash_word t (locate <$> lookup after x) -∗ receiver p x ∗ runtime after None)
       end)%I.

  Definition hash_prepare_spec : iProp Σ :=
    (□ ∀ p x w t, ⌜describes w x t⌝ -∗ ⌜lookup w x = None⌝ -∗ ⌜ready w x = false⌝ -∗
       receiver p x -∗ runtime w None -∗
       WP call_ptr (hash_prepare env) t {{ hash_prepare_post p x w t }})%I.

  Definition hash_action_post (action : effect W answer E) p x w v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜action w out after⌝ ∗
       let '(r, err) := encode_result hash_Z (-1) out in
       ⌜val_to_Z v ssize_t = Some r⌝ ∗ runtime after err)%I.

  Definition hash_handler_spec s : iProp Σ :=
    (□ ∀ p x w, ⌜lookup w x = Some s⌝ -∗ receiver p x -∗ runtime w None -∗
       WP call_ptr (fn_loc (locate s)) p {{ hash_action_post (invoke s x) p x w }})%I.

  Lemma wp_hash_path p x w origin (action : effect W answer E) :
    (forall out after, slot_call lookup missing invoke x w out after -> action origin out after) ->
    (∀ s, hash_handler_spec s) -∗
    hash_not_implemented_spec runtime receiver missing (hash_missing env) -∗
    receiver p x -∗ runtime w None -∗
    hash_path env p (locate <$> lookup w x) (hash_action_post action p x origin).
  Proof.
    iIntros (Hlift) "Hhandlers #Hmiss Hp Hw".
    destruct (lookup w x) as [s|] eqn:Hslot.
    - iPoseProof ("Hhandlers" $! s) as "#Hhandler".
      iPoseProof ("Hhandler" $! p x w with "[] Hp Hw") as "Hcall"; first done.
      iApply (wp_wand with "Hcall"). iIntros (v) "[$ H]".
      iDestruct "H" as (out after Hstep) "Hresult".
      iExists out, after. iFrame. iPureIntro. apply Hlift. by eapply Dispatch.
    - iPoseProof ("Hmiss" $! p x w with "Hp Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & $ & H)".
      iDestruct "H" as (e after He) "Hw".
      iExists (Raised e), after. iSplit; last by iFrame.
      iPureIntro. apply Hlift. by apply Missing.
  Qed.

  Local Notation hashing := (prepared_call lookup ready prepare missing invoke).

  Lemma wp_hash_after_prepare p x w t :
    describes w x t -> lookup w x = None -> ready w x = false ->
    hash_prepare_spec -∗ (∀ s, hash_handler_spec s) -∗
    hash_not_implemented_spec runtime receiver missing (hash_missing env) -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr (hash_prepare env) t
      {{ hash_initialized env p t (hash_action_post (hashing x) p x w) }}.
  Proof.
    iIntros (Ht Hslot Hready) "#Hprepare Hhandlers #Hmiss Hp Hw".
    iPoseProof ("Hprepare" $! p x w t with "[] [] [] Hp Hw") as "H"; [done|done|done|].
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out mid Hstep Hv) "Hmid". destruct out as [[]|e].
    - iRight. iSplit; first done. iDestruct "Hmid" as "[Hhash Hclose]".
      iExists (locate <$> lookup mid x). iFrame "Hhash". iIntros "Hhash".
      iDestruct ("Hclose" with "Hhash") as "[Hp Hw]".
      iApply (wp_hash_path with "Hhandlers Hmiss Hp Hw").
      intros out after Hrun. apply (prepare_once _ _ _ _ _ _ _ _ _ Hslot Hready).
      by exists (Returned tt), mid.
    - iLeft. iSplit; first done. iDestruct "Hmid" as "[$ Hw]".
      iExists (Raised e), mid. iSplit; last by iFrame.
      iPureIntro. apply (prepare_once _ _ _ _ _ _ _ _ _ Hslot Hready).
      by exists (Raised e), mid.
  Qed.

  Theorem wp_PyObject_Hash api :
    hash_code api env -∗ hash_access -∗ hash_prepare_spec -∗
    (∀ s, hash_handler_spec s) -∗
    hash_not_implemented_spec runtime receiver missing (hash_missing env) -∗
    hash_spec runtime receiver (resolve lookup ready) missing
      (prepared_handler lookup prepare missing invoke) api.
  Proof.
    iIntros "#Hcode #Haccess #Hprepare #Hhandlers #Hmiss !>" (p x w) "Hp Hw".
    iDestruct ("Haccess" with "Hp Hw") as (t Ht) "[Hfields Hclose]".
    rewrite /hash_fields. iDestruct "Hfields" as "(Htype & Hword & Hready)".
    iApply (wp_hash_dispatch _ _ _ _ _ (ready w x) (hash_action_post (hashing x) p x w)
      with "Hcode Htype Hword").
    iIntros "Htype Hword". destruct (lookup w x) as [s|] eqn:Hslot.
    - iDestruct ("Hclose" with "[$Htype $Hword]") as "[Hp Hw]".
      rewrite /hash_paths /=. have -> : Some (locate s) = (locate <$> lookup w x) by rewrite Hslot.
      iApply (wp_hash_path with "Hhandlers Hmiss Hp Hw").
      intros out after Hrun. apply (prepared_existing _ _ _ _ _ _ _ _ _ _ Hslot).
      exact (known_slot Hslot Hrun).
    - rewrite /hash_paths /=. iFrame "Hready". iIntros "Hready".
      iDestruct ("Hclose" with "[$Htype $Hword $Hready]") as "[Hp Hw]".
      destruct (ready w x) eqn:Hr.
      + have -> : @None addr = (locate <$> lookup w x) by rewrite Hslot.
        iApply (wp_hash_path with "Hhandlers Hmiss Hp Hw").
        intros out after Hrun. apply (prepared_absent _ _ _ _ _ _ _ _ _ Hslot Hr).
        exact (missing_slot Hslot Hrun).
      + by iApply (wp_hash_after_prepare with "Hprepare Hhandlers Hmiss Hp Hw").
  Qed.
End Hash.
