From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Text TupleView ParseArgs
  ArgumentSlots GraphArguments ArgumentChoice.
From SnakeEyes.Iris Require Import Contract Ownership Methods GraphHandles GraphRoots
  CountedGraph GraphArguments.
From SnakeEyes.CAPI Require Import Ternary Binding Reference CString AsciiConversion
  ParseArgs ArgumentSlots ArgumentWord ArgumentChoice HandleTable HandleDrop RootPointer
  PositionLink.

Section Count.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation state := (counted γ ρ system typ).
  Local Notation ptr := (address tab).
  Local Notation hold := (root γ).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 1%nat).
  Local Notation checked := (testable γ tab).
  Local Notation result := (answer system typ).
  Local Notation chosen := (decision system typ).
  Local Notation model := (arguments system typ).

  (* The same foreign link that provides ordinary promotion can
     account for exactly one additional occurrence of the object. *)
  Lemma wp_promote fn h rs x :
    live h x -> promotes γ tab fn -∗ state h rs None -∗
    WP Call (Val fn) [Val (ptr x)] {{ v,
      ⌜val_to_loc v = Some (ptr x)⌝ ∗ checked x ∗ state h (rs ⊎ {[+ x +]}) None }}.
  Proof.
    iIntros (Hx) "#Hpin Hw".
    iPoseProof ("Hpin" $! (val_of_loc (ptr x)) (Some x)
      (λ y, ⌜y = Some x⌝ ∗ hold x ∗ state h (rs ⊎ {[+ x +]}) None)%I
      with "[] [Hw]") as "H".
    - iPureIntro. apply val_to_of_loc.
    - iDestruct "Hw" as "[Hs Hrest]".
      iApply (run_pin γ h rs x _ Hx with "Hs"). iIntros "Hs Hx". by iFrame.
    - iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (y Hy) "(Hcheck & -> & Hx & Hw)".
      iFrame "Hw Hx". iSplit; first done. iApply "Hcheck".
      iPureIntro. split; [done|apply nonnull].
  Qed.

  Definition initial_word (allow : bool) (t : Id) (old : val) :=
    if allow then val_of_loc (ptr t) else old.

  Lemma decision_word allow t h old :
    let r := chosen allow t h in
    let before := initial_word allow t old in
    let after := patch (encode ptr) [before] (writes r) in
    match result allow t h with
    | Returned x => status r = Returned tt ∧ after = [val_of_loc (ptr x)]
    | Raised e => status r = Raised e ∧ after = [before]
    end.
  Proof.
    unfold answer, decision, initial_word.
    by destruct (read_tuple h t) as [[|x [|y xs]]|], allow.
  Qed.

  Lemma valid_argument h rs t :
    state h rs None -∗ hold t -∗ ⌜heap_closed h ∧ live h t⌝.
  Proof.
    iIntros "[Hs _] Ht". iSplit.
    - by iApply (store_closed with "Hs").
    - by iApply (root_live with "Hs Ht").
  Qed.

  (* The output is still a loan when the parser returns. The
     indicator can gain a root on failure, but only the subsequent
     promotion can add a result to the base multiset. *)
  Theorem wp_counted_parse allow api h rs t f bytes dest old :
    matches (shape allow) bytes ->
    let r := chosen allow t h in
    let prior := initial_word allow t old in
    reader api -∗ hold t -∗ name f bytes -∗ cell dest prior -∗ state h rs None -∗
    WP call_three api (ptr t) (val_of_loc f.1) dest {{ v,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1%Z) 0%Z (status r)).1⌝ ∗
      hold t ∗ name f bytes ∗ cells [dest] (patch (encode ptr) [prior] (writes r)) ∗
      state h rs (pending (status r)) }}.
  Proof.
    iIntros (Hm r prior) "#Hapi Ht Hf Hd Hw".
    iDestruct (valid_argument with "Hw Ht") as %[Hclosed Ht].
    have Hvalid := valid_shape allow bytes t Hm.
    destruct (parse_answer system typ TupleInput (shape allow) (Some t) bytes h
      Hvalid Hclosed Ht) as (out & Hread & Hfits & Hstep).
    have Hrun := proj2 (Hstep out h) (conj eq_refl eq_refl).
    apply (decision_exact system typ allow t) in Hrun as [-> _].
    rewrite one_output in Hfits.
    iPoseProof (counted_words γ ρ system typ cell (encode ptr) put h rs
      (Format TupleInput (Some t) bytes) [dest] [prior] r Hread Hfits
      with "[] [Hd] Hw") as "H"; [iApply word_store|by iFrame|].
    iPoseProof ("Hapi" $! f tt [dest] (shape allow) bytes (Some t)
      (λ report, ⌜report = r⌝ ∗ name f bytes ∗
        cells [dest] (patch (encode ptr) [prior] (writes r)) ∗
        state h rs (pending (status r)))%I with "[] Hf [] [H]") as "H".
    - iPureIntro. by rewrite one_output.
    - done.
    - iApply (run_wand with "H"). by iIntros (a) "(-> & $ & $) $ _".
    - iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (a Hv) "(-> & Hf & Hd & Hw)". by iFrame.
  Qed.

  Definition load_result h rs t f bytes (out : api_result Id Id) v :=
    (hold t ∗ name f bytes ∗ ⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
      success_refs checked out ∗ state h (with_return Some rs out) (pending out))%I.

  (* The generated call to Py_XNewRef is unreachable on failure.
     Keep its foreign contract outside that branch. *)
  Definition pin_when pin (out : api_result Id Id) :=
    success_refs (λ _, promotes γ tab pin) out.

  Theorem wp_guarded_calls allow api pin h rs t f bytes dest old :
    matches (shape allow) bytes ->
    reader api -∗ pin_when pin (result allow t h) -∗ hold t -∗ name f bytes -∗
    cell dest (initial_word allow t old) -∗ state h rs None -∗
    WP call_three api (ptr t) (val_of_loc f.1) dest
      {{ parsed pin dest (load_result h rs t f bytes (result allow t h)) }}.
  Proof.
    iIntros (Hm) "Hapi Hpin Ht Hf Hd Hw".
    iDestruct (valid_argument with "Hw Ht") as %[Hclosed Ht].
    iPoseProof (wp_counted_parse allow api h rs t f bytes dest old Hm
      with "Hapi Ht Hf Hd Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Ht & Hf & Hd & Hw)".
    have Hchoice := decision_word allow t h old.
    destruct (result allow t h) as [x|e] eqn:Hres;
      destruct Hchoice as [Hs Hd]; rewrite Hs in Hv;
      iEval (rewrite Hd) in "Hd"; iEval (rewrite Hs) in "Hw".
    - iDestruct "Hd" as "[[[%Hlayout _] Hd] _]".
      iRight. iSplit; first done. iExists (ptr x). iFrame "Hd". iSplit; first done.
      iPoseProof (wp_promote pin h rs x (choice_live system typ allow t h x Hclosed Ht Hres)
        with "Hpin Hw") as "H".
      iApply (wp_wand with "H"). iIntros (r) "(Hr & Hx & Hw)".
      by iFrame "Ht Hf Hr Hx Hw".
    - iDestruct "Hd" as "[[[%Ha %Hb] Hd] _]".
      iLeft. iSplit; first done. iSplitL "Hd"; first by iExists _; iFrame.
      iFrame "Ht Hf". iSplit; first by iPureIntro; apply val_to_of_loc.
      by iSplit.
  Qed.

  Theorem wp_counted_calls allow api pin h rs t f bytes dest old :
    matches (shape allow) bytes ->
    reader api -∗ promotes γ tab pin -∗ hold t -∗ name f bytes -∗
    cell dest (initial_word allow t old) -∗ state h rs None -∗
    WP call_three api (ptr t) (val_of_loc f.1) dest
      {{ parsed pin dest (load_result h rs t f bytes (result allow t h)) }}.
  Proof.
    iIntros (Hm) "Hapi Hpin Ht Hf Hd Hw".
    iApply (wp_guarded_calls allow api pin h rs t f bytes dest old Hm
      with "Hapi [Hpin] Ht Hf Hd Hw"). by destruct (result allow t h).
  Qed.
End Count.
