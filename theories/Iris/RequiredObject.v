From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ParseArgs ArgumentSlots
  GraphArguments RequiredObject FirstSlot.
From SnakeEyes.Iris Require Import Contract Ownership Methods GraphHandles GraphRoots
  CountedGraph Realization ArgumentSlots GraphArguments.

(* The result is an optional identity. Neither the slot contents
   nor the form of a client handle are fixed by this computation. *)
Section Continuation.
  Context {Σ : gFunctors} {Id P V : Type}.
  Variable load : binding Σ P V.
  Variable pin : binding Σ V (option Id).
  Variable release : binding Σ (option Id) unit.

  Definition consume (r : report Id Id) : binding Σ (P * Id) (option Id).
  Proof.
    refine {| run := λ a Φ,
      let finish := λ y, run release (Some a.2) (λ _, Φ y) in
      match status r with
      | Returned _ => run load a.1 (λ v, run pin v finish)
      | Raised _ => finish None
      end |}.
    iIntros ([slot t] Φ Ψ) "H Hk". destruct (status r).
    - iApply (run_wand with "H"). iIntros (v) "H".
      iApply (run_wand with "H"). iIntros (x) "H".
      iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Theorem realize_consume r :
    realizable load -> realizable pin -> realizable release -> realizable (consume r).
  Proof.
    intros Hload Hpin Hrelease [p t] Φ. iIntros "H".
    rewrite /consume /=. destruct (status r).
    - iMod (Hload p _ with "H") as (v) "H".
      iMod (Hpin v _ with "H") as (x) "H".
      iMod (Hrelease (Some t) _ with "H") as (_) "H". by iExists x.
    - iMod (Hrelease (Some t) _ with "H") as (_) "H". by iExists None.
  Qed.
End Continuation.

Section Count.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)} {P V : Type}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable cell : P -> V -> iProp Σ.
  Variable encode : Id -> V.
  Variable owns : Id -> iProp Σ.
  Variable load : binding Σ P V.
  Variable pin : binding Σ V (option Id).
  Variable release : binding Σ (option Id) unit.
  Local Notation state := (counted γ ρ system typ).
  Local Notation report_at := (receipt system typ).
  Local Notation result := (head_result system typ).
  Local Notation words := (cells cell).

  Definition reads_object : iProp Σ :=
    (∀ d x, cell d (encode x) -∗
      run load d (λ v, ⌜v = encode x⌝ ∗ cell d (encode x)))%I.

  Definition pins_object x : iProp Σ :=
    (∀ h rs, ⌜live h x⌝ -∗ state h rs None -∗
      run pin (encode x) (λ y,
        ⌜y = Some x⌝ ∗ owns x ∗ state h (rs ⊎ {[+ x +]}) None))%I.

  Definition drops_argument t : iProp Σ :=
    (∀ h rs err, root γ t -∗ state h (rs ⊎ {[+ t +]}) err -∗
      run release (Some t) (λ _, state h rs err))%I.

  (* The retained identity may equal the consumed input. Keep the
     acquired occurrence and debit exactly the original occurrence. *)
  Theorem consume_slot p h rs t d ps old tail fallback :
    prepared encode p h t old fallback ->
    let r := report_at p h t in
    let out := chosen system typ p h t fallback in
    let written := patch encode (old :: tail) (writes r) in
    reads_object -∗ success_refs pins_object out -∗ drops_argument t -∗
    root γ t -∗ words (d :: ps) written -∗ state h (rs ⊎ {[+ t +]}) (pending (status r)) -∗
    run (consume load pin release r) (d,t) (λ answer,
      ⌜answer = (encode_result Some None out).1⌝ ∗
      words (d :: ps) written ∗ success_refs owns out ∗
      state h (with_return Some rs out) (pending out))%I.
  Proof.
    iIntros (Hready r out written) "Hread Hpin Hdrop Ht Hd [Hs Hr]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    have Hword := first_word system typ encode p h t old tail fallback Hclosed Hready.
    fold r out written in Hword. cbn [consume run fst snd].
    destruct out as [x|e] eqn:Hout.
    - destruct Hword as (Hs' & Hlive & rest & Hwritten).
      change (written = encode x :: rest) in Hwritten.
      rewrite Hs' Hwritten.
      iDestruct "Hd" as "[Hd Htail]".
      iApply (run_wand with "(Hread Hd)"). iIntros (v) "[-> Hd]".
      iPoseProof ("Hpin" $! h (rs ⊎ {[+ t +]}) with "[//] [$Hs $Hr]") as "H".
      iApply (run_wand with "H"). iIntros (y) "(-> & Hx & Hw)".
      have Hswap : rs ⊎ {[+ t +]} ⊎ {[+ x +]} = rs ⊎ {[+ x +]} ⊎ {[+ t +]}
        by multiset_solver.
      iEval (rewrite Hswap) in "Hw".
      iApply (run_wand with "(Hdrop Ht Hw)"). iIntros (_) "Hw". by iFrame.
    - destruct Hword as [Hs' _]. rewrite Hs'.
      iPoseProof ("Hdrop" $! h rs (Some e) with "Ht [$Hs $Hr]") as "H".
      iApply (run_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.

  Theorem consume_first p h rs t d ps old tail :
    0 < required p ->
    let r := report_at p h t in
    let out := result p h t in
    let written := patch encode (old :: tail) (writes r) in
    reads_object -∗ success_refs pins_object out -∗ drops_argument t -∗
    root γ t -∗ words (d :: ps) written -∗ state h (rs ⊎ {[+ t +]}) (pending (status r)) -∗
    run (consume load pin release r) (d,t) (λ answer,
      ⌜answer = (encode_result Some None out).1⌝ ∗
      words (d :: ps) written ∗ success_refs owns out ∗
      state h (with_return Some rs out) (pending out))%I.
  Proof.
    intros Hfirst. apply (consume_slot p h rs t d ps old tail t).
    by apply required_prepared.
  Qed.
End Count.
