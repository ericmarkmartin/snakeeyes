From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length.
From SnakeEyes.Runtime Require Import BuilderProfile.

Section Read.
  Context `{Countable Id}.
  Implicit Types (x fault : Id) (w after : sequence_state Id)
    (header : sequence_header Id) (family : array_kind) (items : list Id).

  Lemma item_exact fault n x w header family items out after :
    payloads (storage w) !! x = Some (header,Published family items) ->
    (item_action fault n x w out after <-> out = item_result fault items n ∧ after = w).
  Proof.
    intros Hrow. split.
    - intros (hdr & kind & values & Hread & -> & ->).
      rewrite Hrow in Hread. by injection Hread as <- <- <-.
    - intros [-> ->]. by exists header, family, items.
  Qed.

  (* The payload operation agrees with the shared array relation,
     including negative and out-of-range reads. *)
  Lemma item_array_read (policy : builder_profile Id) n x w header family items out after :
    payloads (storage w) !! x = Some (header,Published family items) ->
    (item_action (array_fault policy OutOfBounds) n x w out after <->
      array_read (storage_arrays (builder_effects policy)) items (storage w) n out
        (storage after) ∧ slots after = slots w).
  Proof.
    intros Hrow. rewrite (item_exact _ _ _ _ _ _ _ _ _ Hrow) /item_result. split.
    - intros [-> ->]. split; last done. destruct (at_index items n) eqn:Hindex.
      + by apply ReadHit.
      + by apply ReadMiss.
    - intros [Hread Hslots]. destruct w as [before ks], after as [after ks']; simpl in *.
      subst ks'. inversion Hread as [y Hhit|e final Hmiss [Heq Hafter]]; subst.
      + by rewrite Hhit.
      + by rewrite Hmiss.
  Qed.
End Read.

Section Items.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation check := (typed_regs model γ δ objects aux).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Implicit Types (x : Id) (w : sequence_state Id) (header : sequence_header Id)
    (family : array_kind) (items : list Id).
  Local Notation start := (initial γ η).
  Implicit Types (y : Id) (Q : postcondition Σ (sequence_state Id) Id).

  Definition loaded y x header family items slot : env :=
    (y,unknown) :: start x header family items slot.

  Lemma loaded_evidence y x header family items slot w :
    evidence (loaded y x header family items slot) w ⊣⊢
    published γ η x 1 header family items ∗ ⌜slot_evidence w (sequence_class header) slot⌝.
  Proof. by rewrite /evidence /loaded /initial !big_sepL_cons big_sepL_nil /= left_id right_id. Qed.

  (* Read through the structural borrow, promote to a root, then
     restore the full structural permission before running next. *)
  Lemma item_operation x header family items slot n Q :
    (at_index items n = None -> ∀ w, evidence (start x header family items slot) w -∗
      Q w (Raised fault)) ->
    operation_typed γ δ objects aux (item_action fault n)
      (start x header family items slot) x
      (object_post γ (λ y, loaded y x header family items slot)
        (λ y, at_index items n = Some y) Q).
  Proof.
    intros Hmiss. apply typed_by_update. iIntros (w) "Hx Hw Htypes".
    iEval (rewrite /evidence /initial big_sepL_singleton /= /sequence_type) in "Htypes".
    iDestruct "Htypes" as "[Hpub %Hslot]".
    iDestruct (observe_sequence with "Hw Hpub") as %[_ Hrow].
    iSplit.
    { iPureIntro. exists (item_result fault items n), w. by exists header, family, items. }
    iIntros (out after Hread). apply (item_exact _ _ _ _ _ _ _ _ _ Hrow) in Hread as [-> ->].
    rewrite /item_result. destruct (at_index items n) as [y|] eqn:Hindex.
    - iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
      iDestruct (borrow_index _ _ _ _ _ _ _ _ _ Hindex with "Hpub") as "[Hpub Hb]".
      set profile := BuilderProfile (λ _, sequence_class header) (λ _, limit) (λ _, fault) (λ _, fault).
      iMod (promote_borrow (builder_effects profile) with "Hs Hb") as "(Hs & Hb & Hy)".
      iDestruct (return_borrow with "Hpub Hb") as "[Hpub _]".
      iEval (rewrite Qp.div_2) in "Hpub".
      iModIntro. iFrame "Hx". iSplitL "Hs Hfault".
      + rewrite state_store. iExists _. by iFrame.
      + rewrite /object_post loaded_evidence. by iFrame.
    - iMod (raise_fault with "Hw") as "Hw". iModIntro. iFrame "Hx Hw".
      iApply (Hmiss eq_refl w). rewrite /evidence /initial big_sepL_singleton /= /sequence_type.
      by iFrame.
  Qed.

  Lemma bind_item x header family items slot n zs next Q :
    (at_index items n = None -> ∀ w, evidence (start x header family items slot) w -∗
      Q w (Raised fault)) ->
    (∀ y, at_index items n = Some y ->
      check (loaded y x header family items slot) zs next Q) ->
    check (start x header family items slot) zs (BindItem 0 n next) Q.
  Proof.
    intros Hmiss Hnext.
    eapply TyBindItem; [reflexivity|by apply item_operation|done|exact Hnext].
  Qed.
End Items.
