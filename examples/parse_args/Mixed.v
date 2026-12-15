From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed ParseArgs ParseUnits
  ParseGuards ParseScalars ParseRetype.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseChoice.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs ParseUnits
  ParseProfile ParseChoice ParseTail ParseCursor.
Require SnakeEyes.CAPI.VaList SnakeEyes.CAPI.ParseGuards SnakeEyes.CAPI.ParseScalars.
From SnakeEyes.Examples.ParseArgs Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section AnyFormat.
  Context `{!refinedcG Σ} {W O A Y D K E : Type}.
  Variable abi : projection D K.
  Variable signature : tail_types abi.
  Variable m : unit_model W O A Y E.
  Variable permit : A -> O -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable project : VaList.projection Σ.
  Local Notation parser := (cursor_api abi signature m permit runtime receiver slot project).

  Theorem wp_client_tuple_v kinds client api :
    fntbl_entry client (impl_client_tuple_v api) -∗ parser kinds api -∗ parser kinds client.
  Proof.
    refine (wp_forward_cursor abi signature m permit runtime receiver slot project kinds
      "cursor" client api _). check_forwarder.
  Qed.
End AnyFormat.

Definition abi := ParseChoice.combine scalars guards.
Definition tail_types := ParseTail.join scalar_types guard_types.
Definition signature := [inl ParseScalars.IntOut; inr true].
Definition arguments p c q :=
  [VaList.Ptr (VaList.IntOut i32) p; VaList.Ptr VaList.TypeObject c; VaList.Ptr VaList.ObjectOut q].

Section TypeCheck.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable sm : scalar_model W O E.
  Variable gm : guard_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver type_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable project : VaList.projection Σ.
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation allow := (λ _ _ _, True).
  Local Notation m := (model sm gm).
  Local Notation cells := (mixed_slot ParseScalars.scalar_slot
    (ParseGuards.guard_slot type_ref live address)).
  Local Notation cursor := (VaList.active project).
  Local Notation parser := (cursor_api abi tail_types m allow runtime receiver cells project signature).

  Definition result p old q prev x y cls w (v : val) :=
    (∃ after, (⌜val_to_Z v i32 = Some 0⌝ ∗ cell q prev ∗ ∃ e,
        runtime after (Some e) ∗
         ((⌜truth sm x w (Raised e) after⌝ ∗ ParseScalars.saved i32 p old) ∨
          (∃ b mid, ⌜truth sm x w (Returned b) mid ∧ passes gm (OfType cls) mid y = false ∧
            ParseGuards.mismatch gm (OfType cls) y mid e after⌝ ∗
            ParseScalars.stored i32 p (truth_int IsTrue b)))) ∨
      (∃ b, ⌜val_to_Z v i32 = Some 1 ∧ truth sm x w (Returned b) after ∧
           passes gm (OfType cls) after y = true ∧ live after y ∧ (address after y).2 ≠ 0⌝ ∗
         runtime after None ∗ ParseScalars.stored i32 p (truth_int IsTrue b) ∗
         cell q (val_of_loc (address after y))))%I.

  Theorem wp_after_truth client api h f va p old c cls q prev t x y fmt w :
    contents (arrays (Runtime.ParseScalars.arguments sm)) TuplePayload w t = Some [x;y] ->
    matches_body [112;79;33] fmt ->
    fntbl_entry client (impl_client_tuple_v api) -∗ parser api -∗
    input h t -∗ name f fmt -∗ cursor va (arguments p c q) -∗
    ParseScalars.saved i32 p old -∗ type_ref c cls -∗ cell q prev -∗ runtime w None -∗
    WP Call (Val client) [Val h;Val f.1;Val va] {{ v, input h t ∗ name f fmt ∗
      cursor va (arguments p c q) ∗ type_ref c cls ∗ result p old q prev x y cls w v }}.
  Proof.
    iIntros (Ht Hfmt) "Hfn Hapi Hh Hf Hc Hp Hcls Hq Hw".
    pose ds := [inl (Predicate,p,old);inr (Some c,q,prev)].
    have Hprofile : safe_profile m allow (length signature) w t 2 (units cls) ds fmt.
    { split.
      - split; last done. split; last done. simpl. lia.
      - intros xs ready _. apply unrestricted_scan. }
    iPoseProof (wp_client_tuple_v abi tail_types m allow runtime receiver cells project signature
      with "Hfn Hapi") as "H".
    iPoseProof (wp_cursor abi tail_types m allow runtime receiver cells project signature client h f va
      ds t (units cls) 2 fmt w Hprofile eq_refl with "H Hh Hf Hc [Hp Hcls Hq] Hw") as "H";
      first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (r after [Hv Hrun]) "[Hslots Hw]".
    apply (exact_count m (units cls) t [x;y] w r after Ht eq_refl) in Hrun.
    apply (trace sm gm cls x y w r after) in Hrun.
    inversion Hrun as [e end' Htruth | b mid e end' Htruth Hno Herr | b end' Htruth Hyes]; subst;
      iDestruct "Hslots" as "([_ Hp] & [Hcls Hq] & _)"; iFrame "Hcls"; iExists after.
    - iLeft. iFrame "Hq". iSplit; first done. iExists e. iFrame "Hw". iLeft. by iFrame.
    - iLeft. iFrame "Hq". iSplit; first done. iExists e. iFrame "Hw". iRight. iExists b,mid. by iFrame.
    - iRight. iDestruct "Hq" as "[Hq %Hlive]". iExists b. by iFrame.
  Qed.
End TypeCheck.
