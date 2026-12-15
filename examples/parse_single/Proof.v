From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Calls ParseArgs ParseUnits
  ParseSimple ParseGuards ParseScalars ParseChoice ParseSingle.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseChoice ParseSingle.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs ParseUnits
  ParseProfile ParseChoice ParseSingle.
Require SnakeEyes.CAPI.ParseGuards SnakeEyes.CAPI.ParseScalars.
From SnakeEyes.Examples.ParseSingle Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition mixed := ParseChoice.combine scalars guards.
Definition kinds := [inl ParseScalars.IntOut;inr true].
Definition pair {O} (cls : O) := [inl Predicate;inr (OfType cls)].

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable sm : scalar_model W O E.
  Variable gm : guard_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver type_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Local Notation arg := (live_argument receiver).
  Local Notation allow := (λ _ _ _, True).
  Local Notation values := (Runtime.ParseScalars.scalars sm).
  Local Notation types := (guarded gm).
  Local Notation model := (Runtime.ParseChoice.choice values types).
  Local Notation scalar_cell := ParseScalars.scalar_slot.
  Local Notation type_cell := (ParseGuards.guard_slot type_ref live address).
  Local Notation cells := (mixed_slot scalar_cell type_cell).
  Local Notation number := (single_api scalars values allow runtime receiver scalar_cell
    [ParseScalars.IntOut]).
  Local Notation typed := (single_api guards types allow runtime receiver type_cell [true]).
  Local Notation two := (single_api mixed model allow runtime receiver cells kinds).

  Lemma wp_single_truth client api :
    fntbl_entry client (impl_client_single_truth api) -∗ number api -∗ number client.
  Proof.
    refine (wp_forward_single scalars values allow runtime receiver scalar_cell [ParseScalars.IntOut]
      ["flag"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_single_type client api :
    fntbl_entry client (impl_client_single_type api) -∗ typed api -∗ typed client.
  Proof.
    refine (wp_forward_single guards types allow runtime receiver type_cell [true]
      ["cls";"item"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_single_pair client api :
    fntbl_entry client (impl_client_single_pair api) -∗ two api -∗ two client.
  Proof.
    refine (wp_forward_single mixed model allow runtime receiver cells kinds
      ["flag";"cls";"item"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_truth client api h f x p old fmt w :
    matches_body [112] fmt ->
    fntbl_entry client (impl_client_single_truth api) -∗ number api -∗
    arg h (Some x) -∗ name f fmt -∗ ParseScalars.saved i32 p old -∗ runtime w None -∗
    WP Call (Val client) [Val h;Val f.1;Val p] {{ v,
      arg h (Some x) ∗ name f fmt ∗ ∃ out after,
      ⌜truth sm x w out after ∧ val_to_Z v i32 = Some (encode_result (λ _,1) 0 out).1⌝ ∗
      runtime after (pending out) ∗
      match out with
      | Returned b => ParseScalars.stored i32 p (truth_int IsTrue b)
      | Raised _ => ParseScalars.saved i32 p old
      end }}.
  Proof.
    iIntros (Hfmt) "Hfn Hapi Hh Hf Hp Hw".
    iPoseProof (wp_single_truth with "Hfn Hapi") as "H".
    iPoseProof (wp_convert scalars values allow runtime receiver scalar_cell ParseScalars.IntOut client
      h f (Predicate,p,old) Predicate x fmt w eq_refl Hfmt I with "H Hh Hf [Hp] Hw") as "H";
      first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after [Hv (r & -> & Hstep)]) "[[_ Hp] Hw]".
    apply truth_exact in Hstep as (b & Ht & ->). iExists b,after. destruct b; by iFrame.
  Qed.

  Lemma wp_no_truth client api h f input p old n fmt w :
    (n ≤ 1)%nat -> (n = 0%nat ∨ input = None) ->
    matches_body (body values n [Predicate]) fmt ->
    fntbl_entry client (impl_client_single_truth api) -∗ number api -∗
    arg h input -∗ name f fmt -∗ ParseScalars.saved i32 p old -∗ runtime w None -∗
    WP Call (Val client) [Val h;Val f.1;Val p] {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ arg h input ∗ name f fmt ∗ ParseScalars.saved i32 p old ∗
      ∃ e after, ⌜raise (Runtime.ParseScalars.arguments sm)
        (if Nat.eqb n 0 then OldStyle else WrongCount) w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hn Hreject Hfmt) "Hfn Hapi Hh Hf Hp Hw".
    iPoseProof (wp_single_truth with "Hfn Hapi") as "H".
    have Hprofile : profile values 1 n [Predicate] [(Predicate,p,old)] fmt.
    { split; last done. split; last done. simpl. lia. }
    have Herr : plan n 1 input = rejected (if Nat.eqb n 0 then OldStyle else WrongCount).
    { destruct n as [|[|n]]; first done; last lia. destruct Hreject as [H| ->]; [lia|done]. }
    iPoseProof (wp_invalid scalars values allow runtime receiver scalar_cell [ParseScalars.IntOut]
      client h f [(Predicate,p,old)] input n [Predicate] fmt _ w Hprofile eq_refl Herr
      with "H Hh Hf [Hp] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & ([_ $] & _) & $)".
  Qed.

  Lemma wp_type client api h f x c cls p old fmt w :
    matches_body [79;33] fmt ->
    subtype (calls gm) w (actual_type (calls gm) w x) cls = true ->
    fntbl_entry client (impl_client_single_type api) -∗ typed api -∗
    arg h (Some x) -∗ name f fmt -∗ type_ref c cls -∗ cell p old -∗ runtime w None -∗
    WP Call (Val client) [Val h;Val f.1;Val c;Val p] {{ v,
      ⌜val_to_Z v i32 = Some 1 ∧ live w x ∧ (address w x).2 ≠ 0⌝ ∗ arg h (Some x) ∗
      name f fmt ∗ type_ref c cls ∗ cell p (val_of_loc (address w x)) ∗ runtime w None }}.
  Proof.
    iIntros (Hfmt Htype) "Hfn Hapi Hh Hf Hcls Hp Hw".
    iPoseProof (wp_single_type with "Hfn Hapi") as "H".
    iPoseProof (wp_convert guards types allow runtime receiver type_cell true client h f
      (Some c,p,old) (OfType cls) x fmt w eq_refl Hfmt I with "H Hh Hf [Hcls Hp] Hw") as "H";
      first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hf & H)".
    iDestruct "H" as (out after [Hv (r & -> & Hstep)]) "[[Hcls Hp] Hw]".
    apply (checked_type gm cls x w r after Htype) in Hstep as [-> ->].
    iDestruct "Hp" as "[Hp %Hlive]". by iFrame.
  Qed.

  (* Even if the input is a tuple of length two, a compatibility
     call cannot convert this format. It never invokes the predicate. *)
  Theorem wp_no_pair client api h f p old c cls q prev input n fmt w :
    (n <= 2)%nat -> matches_body (body model n (pair cls)) fmt ->
    fntbl_entry client (impl_client_single_pair api) -∗ two api -∗
    arg h input -∗ name f fmt -∗ ParseScalars.saved i32 p old -∗ type_ref c cls -∗
    cell q prev -∗ runtime w None -∗
    WP Call (Val client) [Val h;Val f.1;Val p;Val c;Val q] {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ arg h input ∗ name f fmt ∗ ParseScalars.saved i32 p old ∗
      type_ref c cls ∗ cell q prev ∗ ∃ e after,
        ⌜raise (Runtime.ParseScalars.arguments sm) OldStyle w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hn Hfmt) "Hfn Hapi Hh Hf Hp Hcls Hq Hw".
    iPoseProof (wp_single_pair with "Hfn Hapi") as "H".
    have Hprofile : profile model (length kinds) n (pair cls)
        [inl (Predicate,p,old);inr (Some c,q,prev)] fmt.
    { split; last done. split; last done. simpl. lia. }
    have Herr : plan n (length (pair cls)) input = rejected OldStyle.
    { rewrite plan_cases; last done. by destruct n as [|[|n]],input. }
    iPoseProof (wp_invalid mixed model allow runtime receiver cells kinds client h f
      [inl (Predicate,p,old);inr (Some c,q,prev)] input n (pair cls) fmt OldStyle w
      Hprofile eq_refl Herr with "H Hh Hf [Hp Hcls Hq] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & ([_ $] & [$ $] & _) & $)".
  Qed.
End Clients.
