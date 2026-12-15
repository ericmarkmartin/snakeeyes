From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Construction.
From SnakeEyes.CAPI Require Import Unary Reference Status Ternary Ssize Binding.

Section Construction.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  (* Holds the reference and private access to the unfinished container.
     A nonempty tuple requires exclusive ownership until publication. *)
  Variable building : array_kind -> loc -> O -> list (option O) -> iProp Σ.

  Definition create_post kind n w v : iProp Σ :=
    (∃ p out after, ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗
      ⌜create model kind n w out after⌝ ∗
      match out with
      | Returned obj => ⌜p.2 <> 0⌝ ∗ building kind p obj (vacant n) ∗ runtime after None
      | Raised e => ⌜p = NULL_loc⌝ ∗ runtime after (Some e)
      end)%I.

  Definition create_spec kind (api : loc) : iProp Σ :=
    (□ ∀ v n w, ⌜val_to_Z v ssize_t = Some n⌝ -∗ runtime w None -∗
      WP Call (Val api) [Val v] {{ create_post kind n w }})%I.

  Definition fill_post kind p obj slots n item w v : iProp Σ :=
    (∃ updated out after, ⌜fill model kind obj slots n item w updated out after⌝ ∗
      building kind p obj updated ∗ int_result runtime status_code out after v)%I.

  Definition fill_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p i q obj slots n item w, ⌜val_to_Z i ssize_t = Some n⌝ -∗
      building kind p obj slots -∗ optional_ref owned_ref (Some item) (val_of_loc q) -∗
      runtime w None -∗ WP call_three api p i q {{ fill_post kind p obj slots n item w }})%I.

  (* A logical change of view at the point the container is published.
     No C call, memory-layout assumption, or reference-count test is needed. *)
  Definition publish : iProp Σ :=
    (□ ∀ kind p obj items w err, building kind p obj (Some <$> items) -∗ runtime w err -∗
       ⌜contents (arrays model) kind w obj = Some items⌝ ∗ owned_ref p obj ∗ runtime w err)%I.

  Definition shared_tuple_spec (api : loc) : iProp Σ :=
    (□ ∀ p i q obj n item w, ⌜val_to_Z i ssize_t = Some n⌝ -∗ ⌜tuple_shared model w obj⌝ -∗
      receiver p obj -∗ optional_ref owned_ref (Some item) (val_of_loc q) -∗ runtime w None -∗
      WP call_three api p i q {{ v, receiver p obj ∗ ∃ e after,
        ⌜reject_item model SharedTuple item w e after⌝ ∗
        int_result runtime status_code (Raised e) after v }})%I.

  Definition create_entry (api : loc) : binding Σ val val :=
    projected_binding (λ v, Call (Val api) [Val v]) id.
  Definition fill_entry api : binding Σ (loc * val * loc) (api_result unit E) :=
    int_binding status_code (λ a, call_three api a.1.1 a.1.2 a.2).
  Definition incoming (q : loc) y := optional_ref owned_ref (Some y) (val_of_loc q).
  Definition loan q y := live_argument receiver q (Some y).

  Theorem create_spec_equiv kind api :
    create_spec kind api ⊣⊢ Iris.Construction.create_spec model runtime index_value
      pointer_value wp_if_precond building kind (create_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (i n w Hi) "Hw";
      iPoseProof ("Hapi" $! i n w with "[//] Hw") as "H";
      iApply (wp_wand with "H"); iIntros (v) "H".
    - iDestruct "H" as (p out after Hv) "(Ht & %Hcreate & H)".
      iExists out, after. iSplit; first done. destruct out as [x|e].
      + iDestruct "H" as "(%Hnz & Hb & $)". iExists p. by iFrame.
      + iDestruct "H" as "[%Heq $]". subst p. done.
    - iDestruct "H" as ([x|e] after Hcreate) "[H Hw]".
      + iDestruct "H" as (p [Hv Hnz]) "[Ht Hb]". iExists p, (Returned x), after. by iFrame.
      + iDestruct "H" as %Hv. iExists NULL_loc, (Raised e), after.
        iFrame "Hw". iSplit; first done. iSplitR; first iApply wp_if_precond_null. done.
  Qed.

  Theorem fill_spec_equiv kind api :
    fill_spec kind api ⊣⊢ Iris.Construction.fill_spec model runtime index_value incoming
      building kind (fill_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i q x slots n y w Hi) "Hb Hin Hw";
      iPoseProof ("Hapi" $! p i q x slots n y w with "[//] Hb Hin Hw") as "H";
      iApply (wp_wand with "H"); iIntros (v) "H".
    - iDestruct "H" as (updated out after Hfill) "[Hb H]".
      iEval (rewrite int_result_equiv) in "H". iDestruct "H" as "[Hz Hw]".
      iExists out. iFrame "Hz". iExists updated, after. by iFrame.
    - iDestruct "H" as (out Hz updated after Hfill) "[Hb Hw]".
      iExists updated, out, after. rewrite int_result_equiv. by iFrame.
  Qed.

  Theorem publish_equiv :
    publish ⊣⊢ Iris.Construction.publish model runtime owned_ref building.
  Proof. done. Qed.

  Theorem shared_tuple_spec_equiv api :
    shared_tuple_spec api ⊣⊢ Iris.Construction.shared_tuple_spec model runtime index_value
      receiver incoming (fill_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p i q x n y w Hi Hshared) "Hp Hin Hw";
      iPoseProof ("Hapi" $! p i q x n y w with "[//] [//] Hp Hin Hw") as "H";
      iApply (wp_wand with "H"); iIntros (v) "H".
    - iDestruct "H" as "[Hp H]". iDestruct "H" as (e after Hreject) "[Hz Hw]".
      iExists (Raised e). iFrame "Hz Hp". iExists e, after. by iFrame.
    - iDestruct "H" as (out Hz) "[$ H]". iDestruct "H" as (e after [-> Hreject]) "Hw".
      iExists e, after. by iFrame.
  Qed.

  Theorem retain_item_spec_equiv api :
    newref_spec runtime receiver owned_ref api ⊣⊢
    Iris.Construction.retain_item_spec runtime pointer_value loan incoming
      (projected_binding (call_ptr api) id).
  Proof.
    iSplit; iIntros "#Hapi !>" (q y w err) "Hq Hw";
      iApply (wp_wand with "(Hapi Hq Hw)"); iIntros (u) "(%Hu & $ & Hin & $)".
    - iDestruct "Hin" as (r [Hr Hnz]) "Hr". assert (r = q) by congruence. subst r.
      iSplit; first done. iExists q. iFrame. by rewrite val_to_of_loc.
    - destruct Hu as [Hu Hnz]. change (val_to_loc u = Some q) in Hu.
      destruct (val_of_to_loc _ _ Hu) as [->|[_ ->]]; last done.
      iFrame "Hin". done.
  Qed.

  Definition singleton_result kind q y w v :=
    (loan q y ∗ object_post runtime owned_ref (singleton_build model kind y w) v)%I.

  Lemma wp_one_start kind make set retain q y w :
    create_spec kind make -∗ fill_spec kind set -∗
    newref_spec runtime receiver owned_ref retain -∗ publish -∗
    loan q y -∗ runtime w None -∗
    WP Call (Val make) [Val (i2v 1 ssize_t)] {{ v, ∃ p,
      ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗
      ((⌜p = NULL_loc⌝ ∗ singleton_result kind q y w v) ∨
       (⌜p.2 <> 0⌝ ∗ WP call_ptr retain q {{ u, ⌜val_to_loc u = Some q ∧ q.2 <> 0⌝ ∗
         WP call_three set p (i2v 0 ssize_t) q {{ status,
           ⌜val_to_Z status i32 = Some 0⌝ ∗ singleton_result kind q y w v }} }})) }}.
  Proof.
    iIntros "Hmake Hset Hretain Hpublish Hq Hw".
    iEval (rewrite create_spec_equiv) in "Hmake".
    iEval (rewrite fill_spec_equiv) in "Hset".
    iEval (rewrite retain_item_spec_equiv) in "Hretain".
    iPoseProof (Iris.Construction.run_one model runtime index_value pointer_value wp_if_precond
      loan incoming owned_ref building kind (create_entry make) (fill_entry set)
      (projected_binding (call_ptr retain) id) q y w (i2v 1 ssize_t) (i2v 0 ssize_t)
      (i2v_bool_Some true ssize_t) (i2v_bool_Some false ssize_t)
      with "Hmake Hset Hretain Hpublish Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as "[[%Hv Hpost]|H]".
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. by rewrite /singleton_result object_post_equiv.
    - iDestruct "H" as (p [Hv Hnz]) "[Ht H]". iExists p. iSplit; first done.
      iFrame "Ht". iRight. iSplit; first done.
      iApply (wp_wand with "H"). iIntros (u) "[$ H]".
      iApply (wp_wand with "H"). iIntros (status) "H".
      iDestruct "H" as (out Hz) "[%Heq Hpost]". subst out.
      iSplit; first done. by rewrite /singleton_result object_post_equiv.
  Qed.
End Construction.
