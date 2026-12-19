From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Errors.
From SnakeEyes.CAPI Require Import Unary Reference Status Errors Exception.
From SnakeEyes.CPython Require Import OptionalAttrFrame OptionalAttrFilter.

Local Open Scope Z_scope.

Section Match.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.

  (* The match reads the class of the raised instance, in the
     post-callback world. Clearing a matching exception can reenter. *)
  Definition attr_matches e :=
    (□ ∀ w err, runtime w (Some err) -∗
      ⌜has_layout_loc (oa_attr_error e) void*⌝ ∗
      ∃ a r, oa_attr_error e ↦{r} val_of_loc a ∗
        (oa_attr_error e ↦{r} val_of_loc a -∗
         WP call_ptr (oa_matches e) a {{ v,
           ⌜val_to_Z v i32 = Some (bool_code (is_missing model Attribute err))⌝ ∗
           runtime w (Some err) }}))%I.

  Variable receiver : loc -> O -> iProp Σ.
  Variable view : exception_view W O E.

  Definition attr_exception_global e :=
    (□ ∀ w err, runtime w (Some err) -∗
      ⌜has_layout_loc (oa_attr_error e) void*⌝ ∗
      ∃ (a : loc) r cls, ⌜class_valid view w cls ∧
          subclass view w (class_of view w err) cls = is_missing model Attribute err⌝ ∗
        oa_attr_error e ↦{r} val_of_loc a ∗
        (oa_attr_error e ↦{r} val_of_loc a -∗ receiver a cls ∗ runtime w (Some err)))%I.

  Lemma attr_matches_from e :
    attr_exception_global e -∗ matches_spec runtime receiver view (oa_matches e) -∗
    attr_matches e.
  Proof.
    iIntros "#Hcell #Htest !>" (w err) "Hw".
    iDestruct ("Hcell" with "Hw") as "[$ H]".
    iDestruct "H" as (a r cls [Hcls Hsub]) "[Ha Hrestore]".
    iExists a,r. iFrame "Ha". iIntros "Ha".
    iDestruct ("Hrestore" with "Ha") as "[Hcls Hw]".
    iPoseProof ("Htest" $! a cls [cls] w err with "[] Hcls Hw") as "Hcall".
    { iPureIntro. by constructor. }
    iApply (wp_wand with "Hcall"). iIntros (v) "(_ & %Hv & $)". iPureIntro.
    by rewrite /accepts /= Bool.orb_false_r Hsub in Hv.
  Qed.

  Lemma attr_filter_from e err w (Φ : val -> iProp Σ) :
    attr_matches e -∗ clear_spec runtime (clear_missing model) (oa_clear e) -∗
    runtime w (Some err) -∗
    ((⌜is_missing model Attribute err = false⌝ -∗ runtime w (Some err) -∗ Φ (i2v (-1) i32)) ∧
     (∀ after, ⌜is_missing model Attribute err = true⌝ -∗
       ⌜clear_missing model err w after⌝ -∗ runtime after None -∗ Φ (i2v 0 i32))) -∗
    attr_filter e Φ.
  Proof.
    iIntros "#Htest #Hclear Hw Hnext".
    iDestruct ("Htest" with "Hw") as "[$ H]".
    iDestruct "H" as (a r) "[Ha Htest']". iExists a,r. iFrame "Ha". iIntros "Ha".
    iApply (wp_wand with "(Htest' Ha)"). iIntros (v) "[%Hv Hw]".
    iExists (bool_code (is_missing model Attribute err)). iSplit; first done.
    destruct (is_missing model Attribute err) eqn:Hmatch.
    - iDestruct "Hnext" as "[_ Hnext]".
      iApply (wp_wand with "(Hclear Hw)"). iIntros (u) "H".
      iDestruct "H" as (after) "[%Hclear Hw]". by iApply ("Hnext" with "[//] [//] Hw").
    - iDestruct "Hnext" as "[Hnext _]".
      by iApply ("Hnext" with "[//] Hw").
  Qed.
End Match.
