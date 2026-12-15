From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract ObjectCall CollectionCall.
From SnakeEyes.CAPI Require Import Unary Stack Reference Binding ObjectCall.

Local Open Scope string_scope.

(* Both calls read the same receiver. Its stack slot stays live through
   the first call even if finalizers reenter the interpreter. *)
Lemma wp_clear_then `{!refinedcG Σ} client (clear next : loc) p (Φ : val -> iProp Σ) :
  fntbl_entry client (unary_function "receiver"
    (expr: (Call (Val clear) [@{expr} use{PtrOp} ("receiver") ]) ;
     Return (Call (Val next) [@{expr} use{PtrOp} ("receiver") ]))%E) -∗
  WP call_ptr clear p {{ _, WP call_ptr next p {{ Φ }} }} -∗
  WP call_ptr client p {{ Φ }}.
Proof.
  iIntros "Hfn H". iApply (wp_unary with "Hfn").
  iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
  wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
  iApply (wp_wand with "H"). iIntros (v) "H".
  iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
  wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
  iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
  iApply (wp_wand with "H"). iIntros (r) "Hr". iApply wps_return. by iFrame.
Qed.

Section CollectionCall.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable valid : W -> O -> Prop.
  Variable action : O -> effect W O E.

  Lemma collection_spec_equiv api :
    (□ ∀ p x w, ⌜valid w x⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p x ∗ object_post runtime owned_ref (action x w) v }})%I
    ⊣⊢ collection_spec runtime receiver valid action (object_binding owned_ref (call_ptr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p x w Hvalid) "Hp Hw";
      iPoseProof ("Hapi" with "[//] Hp Hw") as "H";
      pose proof (object_resources_equiv runtime owned_ref (call_ptr api) (action x) p w
        (receiver p x)) as Hequiv.
    - by iEval (rewrite Hequiv) in "H".
    - by rewrite Hequiv.
  Qed.

  Variable mutable : W -> O -> Prop.
  Variable clear : O -> W -> W -> Prop.

  Lemma wp_after_clear (drop : binding Σ loc unit) next p x w :
    mutable w x -> (∀ mid, clear x w mid -> valid mid x) ->
    clear_spec runtime receiver mutable clear drop -∗
    collection_spec runtime receiver valid action (object_binding owned_ref (call_ptr next)) -∗
    receiver p x -∗ runtime w None -∗
    run drop p (λ _, WP call_ptr next p {{ v, receiver p x ∗
      object_post runtime owned_ref (cleared action clear x w) v }})%I.
  Proof.
    iIntros (Hok Hvalid) "Hdrop Hnext Hp Hw".
    iPoseProof (run_after_clear runtime receiver valid action mutable clear drop
      (object_binding owned_ref (call_ptr next)) p x w Hok Hvalid
        with "Hdrop Hnext Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "H".
    by rewrite (object_resources_equiv runtime owned_ref (call_ptr next) (cleared action clear x)
      p w (receiver p x)).
  Qed.
End CollectionCall.
