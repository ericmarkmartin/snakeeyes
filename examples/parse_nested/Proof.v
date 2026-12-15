From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed ParseArgs ParseUnits
  ParseScalars ParseGrouping ParseNested ParseGroupTuple ParseGroupTruth ParseLostItem.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseNested.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs ParseUnits
  ParseProfile ParseChoice ParseNested.
Require SnakeEyes.CAPI.ParseScalars.
From SnakeEyes.Examples.ParseNested Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition kinds := [ParseScalars.IntOut;ParseScalars.IntOut].
Section Clients.
  Context `{!refinedcG Σ} {W O E : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable sm : scalar_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation values := (Runtime.ParseScalars.scalars sm).
  Local Notation run := (parse ops (immediate values) values).
  Local Notation via := (tuple ops (immediate values) values).

  (* These arguments have the C type int *. Only p is used here.
     Its truth errors are pending when the temporary is released. *)
  Definition flag a d s := (⌜a = Predicate⌝ ∗ ParseScalars.scalar_slot a d s)%I.
  Local Notation direct := (group_api scalars values runtime receiver flag run kinds).
  Local Notation wrapped := (group_api scalars values runtime receiver flag via kinds).

  Lemma wp_client_group client api :
    fntbl_entry client (impl_client_group api) -∗ direct api -∗ direct client.
  Proof.
    refine (wp_forward_group scalars values runtime receiver flag run kinds
      ["left";"right"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_client_tuple_group client api :
    fntbl_entry client (impl_client_tuple_group api) -∗ wrapped api -∗ wrapped client.
  Proof.
    refine (wp_forward_group scalars values runtime receiver flag via kinds
      ["left";"right"] client api _ _); [done|check_forwarder].
  Qed.

  Local Notation left := (λ p old, (Predicate,(Predicate,p,old))).
  Local Notation spec := (nested Predicate Predicate).
  Local Notation saved := (ParseScalars.saved i32).
  Local Notation stored := (ParseScalars.stored i32).
  Local Notation call := (λ client h (f : ParseArgs.input) p q,
    Call (Val client) [Val h;Val f.1;Val p;Val q]).

  Definition observed x w l b after :=
    exists ready next, inspect ops 2 x w (Returned tt) ready /\
      observe ops sm x 0 ready l next /\ observe_child ops sm x next b after.

  Definition post h f x p q old prev fmt w (v : val) :=
    (input h x ∗ name f fmt ∗
      ((⌜val_to_Z v i32 = Some 1⌝ ∗ ∃ l b after,
          ⌜observed x w l b after⌝ ∗ runtime after None ∗
          stored p (truth_int IsTrue l) ∗ stored q (truth_int IsTrue b)) ∨
       (⌜val_to_Z v i32 = Some 0⌝ ∗ ∃ e states after,
          ⌜run spec x w (Answer states (Raised e)) after⌝ ∗ runtime after (Some e) ∗
          slots flag [Predicate;Predicate] [(Predicate,p,old);(Predicate,q,prev)] states)))%I.

  (* No tuple-stability hypothesis. On success, the effects include
     both size methods, three reads and three temporary releases. *)
  Theorem wp_nested client api h f x p q old prev fmt w :
    matches_body [40;112;40;112;41;41] fmt ->
    fntbl_entry client (impl_client_group api) -∗ direct api -∗ input h x -∗ name f fmt -∗
    saved p old -∗ saved q prev -∗ runtime w None -∗
    WP call client h f p q {{ post h f x p q old prev fmt w }}.
  Proof.
    iIntros (Hfmt) "Hfn Hapi Hh Hf Hp Hq Hw".
    have Hvld : valid values spec fmt.
    { rewrite /valid /nested /=. repeat split; try done; lia. }
    iPoseProof (wp_client_group with "Hfn Hapi") as "H".
    iPoseProof (wp_group scalars values runtime receiver flag run kinds client h f
      (nested (left p old) (left q prev)) x fmt w Hvld eq_refl with "H Hh Hf [Hp Hq] Hw") as "H".
    { rewrite /ParseUnits.fresh /flag /=. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as ([states [[]|e]] after [Hv Hrun]) "[Hd Hw]".
    - iLeft. iSplit; first done.
      destruct (proj1 (nested_ok ops sm x w (Answer states (Returned tt)) after)
        (conj Hrun eq_refl)) as (l & b & ready & next & Hlen & Hl & Hb & He).
      injection He as ->. iDestruct "Hd" as "([_ [_ Hp]] & [_ [_ Hq]] & _)".
      iExists l,b,after. iFrame. iPureIntro. by exists ready,next.
    - iRight. iSplit; first done. iExists e,states,after. by iFrame.
  Qed.

  (* Tuple preflight supplies the unique outer argument. When its first
     truth conversion succeeds but the nested item is no longer available,
     the earlier result stays written and the later output is untouched. *)
  Theorem wp_tuple_lost client api h f t x p q old prev fmt w l :
    contents (arrays (ParseUnits.arguments values)) TuplePayload w t = Some [x] ->
    matches_body [40;112;40;112;41;41] fmt ->
    loses_child ops values Predicate x w (truth_int IsTrue l) false ->
    fntbl_entry client (impl_client_tuple_group api) -∗ wrapped api -∗ input h t -∗ name f fmt -∗
    saved p old -∗ saved q prev -∗ runtime w None -∗
    WP call client h f p q {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ input h t ∗ name f fmt ∗
      stored p (truth_int IsTrue l) ∗ saved q prev ∗ ∃ e after,
        ⌜lost_child ops values Predicate x w (truth_int IsTrue l) false e after⌝ ∗
        runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Hlost) "Hfn Hapi Hh Hf Hp Hq Hw".
    have Hvld : valid values spec fmt.
    { rewrite /valid /nested /=. repeat split; try done; lia. }
    iPoseProof (wp_client_tuple_group with "Hfn Hapi") as "H".
    iPoseProof (wp_group scalars values runtime receiver flag via kinds client h f
      (nested (left p old) (left q prev)) t fmt w Hvld eq_refl with "H Hh Hf [Hp Hq] Hw") as "H".
    { rewrite /ParseUnits.fresh /flag /=. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hf & H)".
    iDestruct "H" as (r after [Hv Hrun]) "[Hd Hw]".
    apply (tuple_one ops _ _ _ _ _ _ _ _ Ht) in Hrun.
    apply (failed_lookup ops values Predicate Predicate _ _ _ _ _ _ Hlost) in Hrun as (e & -> & Hfail).
    iDestruct "Hd" as "([_ [_ Hp]] & [_ [_ Hq]] & _)".
    iFrame "Hh Hf Hp Hq". iSplit; first done. iExists e,after. by iFrame.
  Qed.
End Clients.
