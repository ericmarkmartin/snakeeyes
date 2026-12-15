From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Protocol Length Indexed ParseGrouping ParseNested.
From SnakeEyes.Iris Require Import Contract Protocol Indicator ParseNestedRules Bind.

Section Access.
  Context {Σ : gFunctors} {W O E H : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Local Notation seq := (sequence ops).
  Variable capabilities : W -> O -> capability -> bool.
  Variable supports_seq is_bytes : binding Σ H bool.
  Variable size : binding Σ H (api_result (length_value max) E).

  Definition bytes_spec :=
    (□ ∀ h x w, receiver h x -∗ runtime w None -∗ run is_bytes h (λ b,
      ⌜b = bytes ops w x⌝ ∗ receiver h x ∗ runtime w None))%I.

  (* PySequence_Check and PyBytes_Check are observations. Only the
     subsequent PySequence_Size may run a method and change the world. *)
  Definition inspect_code : binding Σ (nat * H) (status E) :=
    dispatch (λ a, let fail := finish (Raised (Diagnostic [] (NeedSequence a.1))) in
      invoke supports_seq a.2 (λ ok,
        if ok then invoke is_bytes a.2 (λ b, if b then fail else
          invoke size a.2 (λ r, finish (measured a.1 r)))
        else fail)).

  Lemma implement_inspect :
    (forall w x, capabilities w x DictFamily = dictionary ops w x) ->
    (forall w x, capabilities w x SequenceItem = has_action seq Fetch w x) ->
    check_spec capabilities runtime receiver CheckSequence supports_seq -∗
    bytes_spec -∗ unary_spec runtime receiver (seq_length seq) size -∗
    inspect_spec ops runtime receiver inspect_code.
  Proof.
    iIntros (Hd Hitem) "#Hseq #Hbytes #Hsize !>". iIntros (n h x w) "Hh Hw".
    pose proof (protocol ops x w (capabilities w x) (Hd w x) (Hitem w x)) as Hel.
    iApply (run_wand with "(Hseq Hh Hw)"). iIntros (ok) "(%Hok & Hh & Hw)".
    rewrite -Hok in Hel. destruct ok.
    - iApply (run_wand with "(Hbytes Hh Hw)"). iIntros (b) "(%Hb & Hh & Hw)".
      rewrite -Hb in Hel. destruct b.
      + iFrame "Hh". iExists w. iFrame. iPureIntro. by rewrite /inspect Hel.
      + iApply (run_unary with "Hsize Hh Hw"). iIntros (r after Hr) "Hh Hw".
        iFrame "Hh". iExists after. iSplit.
        { iPureIntro. rewrite /inspect Hel. by exists r. }
        destruct r as [len|e]; last done. rewrite /measured.
        by destruct (Z.eqb _ _).
    - iFrame "Hh". iExists w. iFrame. iPureIntro. by rewrite /inspect Hel.
  Qed.

  Variable get : binding Σ (H * Z) (api_result H E).
  Variable dismiss : binding Σ unit unit.

  (* A successful lookup carries the reference that will be consumed
     after processing this item. Its handle can alias any earlier item. *)
  Definition item_spec :=
    (□ ∀ h i x w, receiver h x -∗ runtime w None -∗ run get (h,i) (λ r,
      receiver h x ∗ ∃ after, runtime after (pending r) ∗
        match r with
        | Returned q => ∃ y, ⌜sequence_read seq x w i (Returned y) after⌝ ∗ owned q y
        | Raised e => ⌜sequence_read seq x w i (Raised e) after⌝
        end))%I.

  Definition fetch_code : binding Σ (H * nat) (api_result H (fault E)) :=
    dispatch (λ a, invoke get (a.1,Z.of_nat a.2) (λ r,
      match r with
      | Returned q => finish (Returned q)
      | Raised _ => invoke dismiss tt (λ _, finish (Raised (Diagnostic [a.2] NotRetrievable)))
      end)).

  Theorem implement_fetch :
    (□ ∀ q y, owned q y -∗ receiver q y ∗ (receiver q y -∗ owned q y)) -∗
    item_spec -∗ clear_spec runtime (clear ops) dismiss -∗
    fetch_spec ops runtime receiver owned fetch_code.
  Proof.
    iIntros "#Hlend #Hget #Hclear !>" (h i x w) "Hh Hw".
    iApply (run_wand with "(Hget Hh Hw)"). iIntros ([q|e]) "[Hh H]".
    - iDestruct "H" as (after) "[Hw H]". iDestruct "H" as (y Hget) "Hq".
      iFrame "Hh". iExists after. iFrame "Hw". iExists y.
      iSplit; first by iPureIntro; apply fetched. by iApply "Hlend".
    - iDestruct "H" as (mid) "[Hw %Hget]".
      iApply (run_wand with "(Hclear Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hclear) "Hw". iFrame "Hh". iExists after. iFrame.
      iPureIntro. apply unavailable. split; first done. by exists e,mid.
  Qed.
End Access.
