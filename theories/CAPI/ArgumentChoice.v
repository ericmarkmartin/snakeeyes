From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ArgumentSlots ArgumentChoice.
From SnakeEyes.Iris Require Import ParseArgs.
From SnakeEyes.CAPI Require Import Reference Ternary Stack CString AsciiConversion ParseArgs
  ArgumentSlots.

Local Open Scope string_scope.

Section Branch.
  Context `{!refinedcG Σ}.

  Definition parsed (promote dest : loc) (Φ : val -> iProp Σ) v :=
    ((⌜val_to_Z v i32 = Some 0⌝ ∗ dest ↦|void*| ∗ Φ (val_of_loc NULL_loc)) ∨
     (⌜val_to_Z v i32 = Some 1⌝ ∗ ∃ ptr, ⌜has_layout_loc dest void*⌝ ∗
        dest ↦ val_of_loc ptr ∗ WP Call (Val promote) [Val ptr] {{ Φ }}))%I.

  (* Shared tail of the mandatory and optional wrappers. On failure
     this returns without reading the destination at all. *)
  Lemma wps_selection (blocks : gmap label stmt) (a b dest h f api promote : loc)
      (Φ : val -> iProp Σ) :
    blocks !! "#1" = Some (Return (Val NULL_loc))%E ->
    blocks !! "#2" = Some (Return (Call (Val promote) [@{expr} use{PtrOp} (Val dest)]))%E ->
    blocks !! "#3" = Some (Goto "#1")%E ->
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc h -∗ b ↦ val_of_loc f -∗
    WP call_three api h (val_of_loc f) dest {{ parsed promote dest Φ }} -∗
    WPs (if{IntOp i32, Some "#1"}: Call (Val api)
           [@{expr} use{PtrOp} (Val a); use{PtrOp} (Val b); Val dest]
         then Goto "#2" else Goto "#3")%E
      {{ blocks, λ v, a ↦|void*| ∗ b ↦|void*| ∗ dest ↦|void*| ∗ Φ v }}.
  Proof.
    iIntros (Hnull Hpromote Helse Ha Hb) "Ha Hb H".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply @wp_value. iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as "[(%Hv & Hd & H)|[%Hv H]]".
    - iApply wps_if; first exact Hv. simpl.
      iApply wps_goto. { exact Helse. } iNext.
      iApply wps_goto. { exact Hnull. } iNext.
      iApply wps_return. by iFrame.
    - iApply wps_if; first exact Hv. simpl.
      iDestruct "H" as (ptr Hd) "[Hd H]".
      iApply wps_goto. { exact Hpromote. } iNext. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hd with "Hd"). iIntros "Hd".
      iDestruct (forget_pointer _ _ Hd with "Hd") as "Hd".
      iApply (wp_wand with "H"). iIntros (r) "H". iApply wps_return. by iFrame.
  Qed.
End Branch.

Section Choice.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable m : parser W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable allow : bool.
  Variable h : loc.
  Variable f : input.
  Variable bytes : text.
  Variable t : O.
  Variable w : W.
  Local Notation fmt := (shape allow).
  Local Notation action := (parse m TupleInput fmt (Some t)).
  Local Notation valid := (ready live address).
  Local Notation patch_one := (patch (encode (address w)) [val_of_loc h]).

  Definition post v :=
    (live_argument receiver h (Some t) ∗ name f bytes ∗
      ∃ out after, ⌜choose m allow t w out after⌝ ∗
       ⌜match out with Returned x => val_to_loc v = Some (address w x) | Raised _ => True end⌝ ∗
       new_ref_result runtime owned out after v)%I.

  Lemma selected_word r after :
    h = address w t -> valid w t -> action w r after ->
    (match status r with
     | Returned _ => Forall (valid after) (omap id (writes r))
     | Raised _ => True end) ->
    match selected t r with
    | Returned x => status r = Returned tt /\ patch_one (writes r) = [val_of_loc (address w x)]
                    /\ valid w x
    | Raised e => status r = Raised e /\ patch_one (writes r) = [val_of_loc h]
    end.
  Proof.
    intros Hh Ht Hrun. apply (cases m allow t) in Hrun as
      [[e ->]|[(-> & _ & _ & ->)|[x (-> & _ & ->)]]].
    - done.
    - by rewrite Hh.
    - simpl. intros Hxs. inversion Hxs. split; first done. split; done.
  Qed.

  Definition continuation promote dest := parsed promote dest post.

  Lemma wp_calls api promote dest :
    matches fmt bytes -> h = address w t -> live w t ->
    parse_api live address m runtime receiver TupleInput 1 api -∗
    xnewref_spec runtime owned live address promote -∗
    live_argument receiver h (Some t) -∗ name f bytes -∗
    cell dest (val_of_loc h) -∗ runtime w None -∗
    WP call_three api h (val_of_loc f.1) dest {{ continuation promote dest }}.
  Proof.
    iIntros (Hmatch Hh Ht) "#Hapi #Hkeep Ht Hfmt Hd Hw".
    iAssert (⌜valid w t⌝)%I as %Hvalid.
    { iDestruct "Ht" as "[%Hnz _]". iPureIntro. split; first done. by rewrite -Hh. }
    iPoseProof ("Hapi" $! h f tt [dest] [val_of_loc h] fmt bytes (Some t) w
      with "[] Ht Hfmt [] [Hd] Hw") as "H".
    { iPureIntro. split; first by apply valid_shape. by rewrite one_output. }
    { done. }
    { by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "(Ht & Hfmt & _ & H)".
    iDestruct "H" as (after Hparse) "[Hslots Hw]".
    iEval (rewrite slots_equiv) in "Hslots".
    iDestruct "Hslots" as "(_ & Hd & %Hlive)".
    have Hword := selected_word r after Hh Hvalid Hparse Hlive.
    have Hresult : choose m allow t w (selected t r) after by exists r.
    destruct (selected t r) as [x|e].
    - destruct Hword as (Hs & Hd & Hx).
      have Hsame := proj1 (choose_success _ _ _ _ _ _ Hresult). subst after.
      rewrite Hs in Hv. iEval (rewrite Hd) in "Hd". iEval (rewrite Hs) in "Hw".
      iDestruct "Hd" as "[[[%Ha _] Hd] _]".
      iRight. iSplit; first done. iExists (address w x). iFrame "Hd". iSplit; first done.
      iPoseProof ("Hkeep" $! (val_of_loc (address w x)) (Some x) w None with "[] Hw") as "H".
      { iPureIntro. split; first apply Hx. split; [apply val_to_of_loc|apply Hx]. }
      iApply (wp_wand with "H"). iIntros (u) "(%Hu & Hx & Hw)".
      rewrite val_to_of_loc in Hu. iFrame "Ht Hfmt".
      iExists (Returned x),w. by iFrame.
    - destruct Hword as [Hs Hd]. rewrite Hs in Hv.
      iEval (rewrite Hd) in "Hd". iEval (rewrite Hs) in "Hw".
      iDestruct "Hd" as "[[[%Ha %Hv'] Hd] _]".
      iLeft. iSplit; first done. iSplitL "Hd"; first by iExists (val_of_loc h); iFrame.
      iFrame "Ht Hfmt". iExists (Raised e),after. iFrame "Hw".
      iSplit; first done. iPureIntro. apply val_to_of_loc.
  Qed.
End Choice.

Section Required.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable address : W -> O -> loc.
  Variable m : parser W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  (* The original client starts with an uninitialized slot and only
     accepts a mandatory O. Its successful and error postconditions
     coincide with the mandatory specialization of the new contract. *)
  Lemma required_equiv h f bytes t w v :
    held address m runtime receiver owned h f bytes t w v ⊣⊢
    post address m runtime receiver owned false h f bytes t w v.
  Proof.
    iSplit.
    - iIntros "($ & $ & H)". iDestruct "H" as (r after Hparse) "H".
      destruct (cases m false t w r after Hparse) as
        [[e ->]|[(_ & Hno & _)|[x (-> & Hx & ->)]]]; try discriminate.
      + iExists (Raised e),after. iFrame.
        iPureIntro. by exists (rejected e).
      + iDestruct "H" as (y [Hy [_ Hv]]) "[Hy Hw]".
        rewrite Hx in Hy. injection Hy as <-.
        iExists (Returned x),w. iFrame. iSplit; last done.
        iPureIntro. by exists (accepted [x]).
    - iIntros "($ & $ & H)". iDestruct "H" as (out after [r [Hparse ->]] Hv) "H".
      iExists r,after. iSplit; first done.
      destruct (cases m false t w r after Hparse) as
        [[e ->]|[(_ & Hno & _)|[x (-> & Hx & ->)]]]; try discriminate.
      + done.
      + iExists x. by iFrame.
  Qed.
End Required.
