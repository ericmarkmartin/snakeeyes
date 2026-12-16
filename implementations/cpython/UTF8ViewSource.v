From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers.
From SnakeEyes.Iris Require Import StringBuffers.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import UTF8ViewRead UTF8ViewFrame UTF8ViewEnsure UTF8ViewWarm.

Local Open Scope Z_scope.

Section Source.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Let cm := codecs model.
  Let tm := strings cm.

  Definition view_finish p x w k n :=
    (receiver p x ∗ ∃ out after, ⌜utf8_view model x w out after ∧ encoded_size out = n⌝ ∗
      borrowed runtime read_loan missing out after (val_of_loc k))%I.

  Definition view_filled p x w s status :=
    (receiver p x ∗
      ((⌜status = 0⌝ ∗ ∃ k data after,
         ⌜cache model x w (Returned k) after ∧ encode_relation cm w UTF8 None x s data ∧
           location model UTF8View after x = Some k ∧ utf8_cache tm after x = Some data ∧
           payload tm after x = Some s⌝ ∗ view_kept p k data (runtime after None)) ∨
       (⌜status = -1⌝ ∗ ∃ err after,
         ⌜cache model x w (Raised err) after ∨
           (existsb surrogate s = true ∧ fail model Surrogate w err after)⌝ ∗
         runtime after (Some err))))%I.

  Definition view_source e p x w : iProp Σ :=
    match payload tm w x with
    | None => WP Call (Val (ve_bad e)) [] {{ _,
        receiver p x ∗ ∃ err after, ⌜fail model ExpectedText w err after⌝ ∗ runtime after (Some err) }}
    | Some s =>
        match utf8_cache tm w x with
        | Some data => ∃ k, ⌜location model UTF8View w x = Some k⌝ ∗
            receiver p x ∗ view_kept p k data (runtime w None)
        | None => view_meta p NULL_loc 0 ∗ (view_meta p NULL_loc 0 -∗
            WP call_ptr (ve_fill e) p {{ view_status (view_filled p x w s) }})
        end
    end%I.

  Definition view_open e p x w :=
    (view_receiver p (bool_decide (is_Some (payload tm w x))) ∗
     (view_receiver p (bool_decide (is_Some (payload tm w x))) -∗ view_source e p x w))%I.

  Definition view_protocol e :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ view_open e p x w)%I.

  Lemma view_publish p x w s status :
    payload tm w x = Some s -> utf8_cache tm w x = None ->
    view_filled p x w s status -∗ view_ready p (view_finish p x w) status.
  Proof.
    iIntros (Hs Hcache) "[Hp [[-> Hgood]|[-> Hbad]]]".
    - iDestruct "Hgood" as (k data after Hstep) "Hkept".
      iApply (view_kept_ready with "Hkept"). iIntros "Hloan".
      iFrame "Hp". iExists (Returned (k, data)), after. iFrame "Hloan".
      rewrite /utf8_view Hs Hcache. done.
    - iDestruct "Hbad" as (err after Hstep) "Hafter".
      rewrite /view_ready bool_decide_true; last done. iFrame "Hp".
      iExists (Raised err), after. rewrite /utf8_view Hs Hcache /borrowed /missing.
      iFrame. iPureIntro. split; first done. apply val_to_of_loc.
  Qed.

  (* The source interpretation attaches physical storage to a cached
     entry. On a miss it supplies only the lower-level writer call. *)
  Lemma wp_view_source e p x w :
    view_router e -∗ view_source e p x w -∗
    view_branch e p (bool_decide (is_Some (payload tm w x))) (view_finish p x w).
  Proof.
    iIntros "#Hrouter Hsource". rewrite /view_source /view_branch.
    destruct (payload tm w x) as [s|] eqn:Hs; last first.
    { rewrite bool_decide_false; last by intros [? ?].
      iApply (wp_wand with "Hsource"). iIntros (r) "[$ Hbad]".
      iDestruct "Hbad" as (err after Hfail) "Hafter". iExists (Raised err), after.
      rewrite /utf8_view Hs /borrowed /missing. iFrame.
      iPureIntro. split; last apply val_to_of_loc. split; last done. by exists err. }
    rewrite bool_decide_true; last by eexists.
    destruct (utf8_cache tm w x) as [data|] eqn:Hcache.
    - iDestruct "Hsource" as (k Hk) "[Hp Hkept]".
      iApply (wp_view_hot with "Hrouter Hkept"). iIntros "Hloan". iFrame "Hp".
      iExists (Returned (k, data)), w. iFrame "Hloan".
      rewrite /utf8_view Hs Hcache. iPureIntro. split; last done. by exists k.
    - iDestruct "Hsource" as "[Hmeta Hwrite]". iDestruct "Hrouter" as "[Hentries Hensure]".
      iApply (wp_unicode_ensure_utf8 with "Hensure Hentries [] Hmeta").
      { iApply wp_if_precond_null. }
      rewrite bool_decide_true; last done. iIntros "Hmeta".
      iApply (wp_wand with "(Hwrite Hmeta)"). iIntros (r) "(%status & %Hr & Hafter)".
      iExists status. iSplit; first done. by iApply (view_publish with "Hafter").
  Qed.
End Source.
