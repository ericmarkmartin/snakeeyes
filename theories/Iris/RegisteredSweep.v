From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheProgram.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedGraph CountedTransition
  RegisteredResult.

(* A registered service preserves the visible world independently of
   its ledger. Sweep the graph when all record permissions are back.
   A service requiring a fixed reserve can run again only if its
   availability premises are proved for the smaller graph. *)
Section Sweep.
  Context `{Countable Id} {S : Type}.
  Implicit Types (rs : gmultiset Id) (out : api_result Id Id).
  Definition at_return rs out := with_indicator (register rs (issued Some out)) (pending out).
  Definition after_close rs out := with_indicator rs (pending out).

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation facts h := (group_facts γ (records h)).
  Local Notation state h := (counted γ h η).
  Local Notation result h := (returned γ h η).

  Lemma sweep_counted h (s : S) rs err :
    let roots := with_indicator rs err in
    facts h -∗ state h s rs err ==∗
    facts (sweep h roots) ∗ state (sweep h roots) s rs err ∗
      retired_facts γ (candidates h roots).
  Proof.
    iIntros (roots) "Hfacts (Hs & Hg & He)".
    iMod (trace_sweep γ h roots with "[$Hs $Hfacts]") as "([Hs Hfacts] & Hd & _)".
    iModIntro. by iFrame.
  Qed.

  Theorem sweep_returned h (s : S) rs out :
    let roots := at_return rs out in
    facts h -∗ result h rs out s ==∗
    facts (sweep h roots) ∗ result (sweep h roots) rs out s ∗
      retired_facts γ (candidates h roots).
  Proof.
    iIntros (roots) "Hfacts [Hout Hw]".
    iMod (sweep_counted h s _ _ with "Hfacts Hw") as "(Hfacts & Hw & Hd)".
    iModIntro. by iFrame.
  Qed.

  Theorem close_returned release h (s : S) rs out :
    let base := after_close rs out in
    let last := sweep h base in
    facts h -∗ result h rs out s ==∗
    facts last ∗ state last (close_with release out s) rs (pending out) ∗
      retired_facts γ (candidates h base).
  Proof.
    iIntros (base last) "Hfacts Hr".
    iMod (release_with γ h η release rs out s with "Hr") as "Hw".
    by iApply (sweep_counted h _ _ _ with "Hfacts Hw").
  Qed.

  (* The first sweep sees the new reference or the pending error.
     Releasing the reply removes exactly the former. A second sweep
     may collect further objects, while preserving any input aliases. *)
  Theorem sweep_close release h (s : S) rs out :
    let live := at_return rs out in
    let mid := sweep h live in
    let base := after_close rs out in
    let last := sweep mid base in
    facts h -∗ result h rs out s ==∗
    facts last ∗ state last (close_with release out s) rs (pending out) ∗
      retired_facts γ (candidates h live) ∗ retired_facts γ (candidates mid base).
  Proof.
    iIntros (live mid base last) "Hfacts Hr".
    iMod (sweep_returned h s rs out with "Hfacts Hr") as "(Hfacts & Hr & Hd)".
    iMod (close_returned release mid s rs out with "Hfacts Hr") as "(Hfacts & Hw & Hlast)".
    iModIntro. by iFrame.
  Qed.
End Sweep.
