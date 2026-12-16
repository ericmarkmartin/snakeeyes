From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import ReservePool ReferenceCounts ReleaseCounts
  ListRows ListRuntime ListResizeFrame ListRepeatSlot ListRepeatReserve
  ListExtendFrame ListExtendCounts ListExtendView ListExtendStorage ListExtendLoan.

Local Open Scope Z_scope.

Section Rows.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).

  Variable effects : sequence_effects Id loc.

  Definition extension_outcome w x header xs ys v :=
    ((⌜v = i2v (-1) i32 ∧ ys ≠ []⌝ ∗ ∃ err,
        ⌜on_build_error effects AllocationFailed w err w⌝ ∗ runtime w (Some err)) ∨
     (⌜v = i2v 0 i32 ∧ Z.of_nat (length (xs ++ ys)) ≤ max_int i64⌝ ∗
       runtime (put_payload w x header (Published ListPayload (xs ++ ys))) None))%I.

  Theorem wp_extension_rows e api env r malloc l is_list q t w x header xs ys (P : iProp Σ) :
    resize_error r = rl_oom l -> payloads w !! x = Some (header, Published ListPayload xs) ->
    extension_config token e api is_list env r malloc -∗ repeat_exhausted effects reserve l -∗
    extension_loan token γ η ptr is_list q t w x ys P -∗ runtime w None -∗
    WP call_pair api (ptr x) q {{ v, P ∗ extension_outcome w x header xs ys v }}.
  Proof.
    iIntros (Herr Hx) "Hcode #Hoom Hloan Hw".
    iDestruct "Hw" as (roots pool Hresident) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iEval (rewrite /list_rows (big_sepM_delete _ _ _ _ Hx)) in "Hrows".
    iDestruct "Hrows" as "[[Hpub Hentry] Hrest]".
    iDestruct ("Hloan" with "Hseq Hrest") as (flags src frac Hlive)
      "(Hseq & Hview & Hrestore)".
    set R := (∃ next err, ⌜on_build_error effects AllocationFailed w err w⌝ ∗
      reserve next (Some err))%I.
    iPoseProof (wp_extension_storage token ptr outside e api env r malloc is_list q t
      flags src frac w roots x header xs ys R (reserve pool None) Hlive
      with "Hcode Hview Hentry Hcounts [Hpool]") as "Hrun".
    { iSplit; last done. rewrite /resize_report Herr. by iApply ("Hoom" $! w with "Hpool"). }
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (v) "[Hview Hout]".
    iDestruct ("Hrestore" with "Hview") as "[Hrest $]".
    iDestruct "Hout" as "[(%Hbad & Hentry & Hcounts & HR)|(%Hgood & Hentry & Hcounts & Hpool)]".
    - iDestruct "HR" as (next err Herror) "Hpool".
      iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hx with "Hpub Hentry Hrest") as "Hrows".
      iModIntro. iLeft. iSplit; first done. iExists err. iSplit; first done.
      iExists roots, next. by iFrame.
    - iAssert (⌜Z.of_nat (length (xs ++ ys)) ≤ max_int i64⌝)%I as %Hfit.
      { iDestruct "Hentry" as (base cap f _) "(_ & _ & _ & Hslots)".
        iDestruct (slots_half_bound with "Hslots") as %Hhalf.
        iPureIntro. rewrite length_fmap in Hhalf. lia. }
      iMod (extension_commit _ _ _ _ _ _ _ w roots pool x header xs ys Hresident Hlive
        with "Hseq Hpub Hcounts Hupper Hrest Hentry Hpool") as "Hw".
      iModIntro. iRight. by iFrame.
  Qed.
End Rows.
