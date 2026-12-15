From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Keyed.
From SnakeEyes.CAPI Require Import Binary Ternary Status Reference Binding ObjectCall Output.

Definition key_expr api (a : loc * loc) := call_pair api a.1 a.2.
Definition assign_expr api (a : loc * loc * loc) :=
  call_three api a.1.1 (val_of_loc a.1.2) a.2.

Section Keyed.
  Context `{!refinedcG Σ} {W O E K : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable key : loc -> K -> iProp Σ.
  Variable valid : W -> O -> K -> Prop.

  Lemma object_keyed_equiv (action : O -> K -> effect W O E) api :
    (□ ∀ p q x k w, ⌜valid w x k⌝ -∗ receiver p x -∗ key q k -∗ runtime w None -∗
       WP call_pair api p q {{ v, receiver p x ∗ key q k ∗
         object_post runtime owned (action x k w) v }})%I ⊣⊢
    keyed_spec runtime receiver key valid action (object_binding owned (key_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p q x k w Hvalid) "Hp Hq Hw";
      iPoseProof ("Hapi" with "[//] Hp Hq Hw") as "H".
    - rewrite -object_resources_equiv. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)".
    - iEval (rewrite -object_resources_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Definition integer_post {R} (encode : R -> Z) (action : api_result R E -> W -> Prop) v :=
    (∃ out after, ⌜action out after⌝ ∗ int_result runtime encode out after v)%I.

  Lemma int_effect_equiv {R A} (encode : R -> Z) (call : A -> expr)
      arg (action : effect W R E) w (resources : iProp Σ) :
    WP call arg {{ v, resources ∗ integer_post encode (action w) v }} ⊣⊢
    run_effect runtime (int_binding encode call) arg action w (λ _ _, resources).
  Proof.
    iSplit; iIntros "H"; iApply (wp_wand with "H"); iIntros (v) "H".
    - iDestruct "H" as "[HR H]". iDestruct "H" as (out after Hout) "H".
      iEval (rewrite int_result_equiv) in "H". iDestruct "H" as "[Hv Hw]".
      iExists out. iFrame "Hv". iExists after. by iFrame.
    - iDestruct "H" as (out Hv after Hout) "[$ Hw]".
      iExists out, after. rewrite int_result_equiv. by iFrame.
  Qed.

  Lemma int_keyed_equiv {R} (action : O -> K -> effect W R E) (encode : R -> Z) api :
    (□ ∀ p q x k w, ⌜valid w x k⌝ -∗ receiver p x -∗ key q k -∗ runtime w None -∗
       WP call_pair api p q {{ v, receiver p x ∗ key q k ∗
         integer_post encode (action x k w) v }})%I ⊣⊢
    keyed_spec runtime receiver key valid action (int_binding encode (key_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p q x k w Hvalid) "Hp Hq Hw";
      iPoseProof ("Hapi" with "[//] Hp Hq Hw") as "H".
    - rewrite -int_effect_equiv. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)".
    - iEval (rewrite -int_effect_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] $]".
  Qed.

  Lemma assign_equiv (action : O -> K -> O -> effect W unit E) api :
    (□ ∀ p q r x k y w, ⌜valid w x k⌝ -∗ receiver p x -∗ key q k -∗
      receiver r y -∗ runtime w None -∗ WP call_three api p (val_of_loc q) r
        {{ v, receiver p x ∗ key q k ∗ receiver r y ∗
          status_post runtime (action x k y w) v }})%I ⊣⊢
    assign_spec runtime receiver key valid action (int_binding status_code (assign_expr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p q r x k y w Hvalid) "Hp Hq Hr Hw";
      iPoseProof ("Hapi" with "[//] Hp Hq Hr Hw") as "H".
    - rewrite -int_effect_equiv. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $)".
    - iEval (rewrite -int_effect_equiv) in "H".
      iApply (wp_wand with "H"). iIntros (v) "[($ & $ & $) $]".
  Qed.

  Local Notation result := (api_result (option O) E).

  Definition optional_entry (api : loc) : binding Σ (loc * loc) result :=
    reference_output owned optional_status (λ out, (encode_result id None out).1)
      (λ a : loc * loc, call_three api a.1 (val_of_loc a.2)).

  Definition optional_result (action : result -> W -> Prop) slot status : iProp Σ :=
    (∃ out after (ptr : loc), ⌜action out after⌝ ∗
      ⌜val_to_Z status i32 = Some (optional_status out)⌝ ∗ slot ↦ val_of_loc ptr ∗
      let '(item, err) := encode_result id None out in
      optional_ref owned item (val_of_loc ptr) ∗ runtime after err)%I.

  Lemma output_keyed_equiv (action : O -> K -> effect W (option O) E) api :
    (□ ∀ p q slot x k w, ⌜valid w x k⌝ -∗ receiver p x -∗ key q k -∗
      slot ↦|void*| -∗ runtime w None -∗ WP call_three api p (val_of_loc q) slot
        {{ v, receiver p x ∗ key q k ∗ optional_result (action x k w) slot v }})%I ⊣⊢
    keyed_spec runtime receiver key valid action (optional_entry api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p q x k w Hvalid) "Hp Hq Hw". iIntros (slot) "Hslot".
      iApply (wp_wand with "(Hapi [//] Hp Hq Hslot Hw)"). iIntros (v) "(Hp & Hq & H)".
      iDestruct "H" as (out after ptr Hout Hz) "[Hslot H]".
      iExists out, ptr. iFrame "Hslot". iSplit; first done.
      destruct out; iDestruct "H" as "[$ Hw]"; iExists after; by iFrame.
    - iIntros "#Hapi !>" (p q slot x k w Hvalid) "Hp Hq Hslot Hw".
      iPoseProof ("Hapi" with "[//] Hp Hq Hw") as "H".
      iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
      iDestruct "H" as (out ptr Hz) "(Hslot & Hp & H)".
      iDestruct "H" as (after Hout) "[[$ $] Hw]". iExists out, after, ptr.
      destruct out; by iFrame.
  Qed.

  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition borrow_result (action : result -> W -> Prop) v : iProp Σ :=
    (∃ out after, ⌜action out after⌝ ∗ let '(item, err) := encode_result id None out in
      ⌜borrowed live address after item v⌝ ∗ runtime after err)%I.

  Lemma borrow_keyed_equiv (action : O -> K -> effect W (option O) E) api :
    (□ ∀ p q x k w, ⌜valid w x k⌝ -∗ receiver p x -∗ key q k -∗ runtime w None -∗
       WP call_pair api p q {{ v, receiver p x ∗ key q k ∗
         borrow_result (action x k w) v }})%I ⊣⊢
    borrow_spec runtime receiver key valid pointer_value live address action
      (projected_binding (key_expr api) id).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" ([p q] [x k] w Hvalid) "[Hp Hq] Hw".
      iApply (wp_wand with "(Hapi [//] Hp Hq Hw)"). iIntros (v) "($ & $ & H)".
      iDestruct "H" as (out after Hout) "H".
      iExists out, after. iSplit; first done.
      destruct out; iDestruct "H" as "[%Hb $]"; iPureIntro; by apply borrowed_equiv.
    - iIntros "#Hapi !>" (p q x k w Hvalid) "Hp Hq Hw".
      iPoseProof ("Hapi" $! (p,q) (x,k) w with "[//] [Hp Hq] Hw") as "H"; first by iFrame.
      iApply (wp_wand with "H"). iIntros (v) "[[$ $] H]".
      iDestruct "H" as (out after Hout Hb) "Hw".
      iExists out, after. iSplit; first done.
      destruct out; iFrame; iPureIntro; by apply borrowed_equiv.
  Qed.
End Keyed.
