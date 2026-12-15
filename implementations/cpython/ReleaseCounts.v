From iris.algebra Require Import gmultiset.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReferenceCounts Increment CountWord
  Immortal Decrement Release ReleaseCode.

Local Open Scope Z_scope.

Lemma mortal_release refs n :
  count_matches (S refs) n -> immortal n = false -> n <> 1 ->
  count_matches refs (n - 1).
Proof.
  intros Hcount Hmortal Hne.
  rewrite /immortal bool_decide_eq_false in Hmortal.
  have Heq := mortal_exact _ _ Hcount ltac:(lia).
  rewrite Nat2Z.inj_succ in Heq. destruct Hcount as [Hrange _].
  rewrite /count_matches. lia.
Qed.

Section Remainder.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Implicit Types (x y : Id) (h : object_heap Id) (roots : gmultiset Id).

  Definition upper_cell x (entry : option (object_record Id)) : iProp Σ :=
    if entry is Some _ then upper_half (ptr x) else emp%I.

  Definition upper_words h : iProp Σ :=
    ([∗ map] x ↦ entry ∈ h, upper_cell x entry)%I.

  (* Counts for all objects except x, computed against the original
     graph and the root multiset after dropping the caller's token. *)
  Definition other_counts h roots x : iProp Σ :=
    (([∗ map] y ↦ d ∈ delete x h, count_cell ptr outside h roots y d) ∗
     ([∗ map] y ↦ d ∈ delete x h, upper_cell y d))%I.

  Lemma remove_count h roots x d :
    object_at h x d -> physical_counts ptr outside h roots -∗ upper_words h -∗
    ∃ n q, ⌜count_matches (external_count outside h x + multiplicity x roots)%nat n /\
              (n = max_int u32 \/ q = 1%Qp)⌝ ∗
      full_count (ptr x) n q ∗ other_counts h (roots ∖ {[+ x +]}) x ∗
      (∀ m, ⌜m ∈ u32⌝ -∗ ⌜n = max_int u32 -> m = n⌝ -∗
        full_count (ptr x) m q -∗ low_count (ptr x) m ∗ upper_half (ptr x)).
  Proof.
    intros Hx. rewrite /physical_counts /upper_words.
    rewrite (big_sepM_delete _ h x (Some d) Hx) (big_sepM_delete upper_cell h x (Some d) Hx).
    iIntros "[Hlow Hothers] [Hhigh Hrest]".
    iDestruct "Hlow" as (n Hmatch) "Hlow".
    iDestruct (join_count with "Hlow Hhigh") as (q Hq) "(Hcount & Hclose)".
    iExists n, q. iFrame "Hcount Hclose Hrest". iSplit; first done.
    iApply (big_sepM_mono with "Hothers"). intros y entry Hy.
    apply lookup_delete_Some in Hy as [Hne _].
    rewrite /count_cell multiplicity_difference multiplicity_singleton_ne; last congruence.
    by rewrite Nat.sub_0_r.
  Qed.

  Lemma restore_count h roots x d n :
    object_at h x d ->
    count_matches (external_count outside h x + multiplicity x roots)%nat n ->
    other_counts h roots x -∗ low_count (ptr x) n -∗ upper_half (ptr x) -∗
    physical_counts ptr outside h roots ∗ upper_words h.
  Proof.
    intros Hx Hmatch. iIntros "[Hothers Hrest] Hlow Hhigh".
    rewrite /physical_counts /upper_words.
    rewrite (big_sepM_delete _ h x (Some d) Hx) (big_sepM_delete upper_cell h x (Some d) Hx).
    iFrame "Hothers Hrest Hhigh". iExists n. by iFrame.
  Qed.
End Remainder.

Section CountedRelease.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable finalize : Id -> option E -> object_heap Id -> object_heap Id -> Prop.
  Implicit Types (x : Id) (h : object_heap Id) (roots : gmultiset Id).

  Definition release_runtime :=
    counted_runtime γ ptr outside (λ h err, (upper_words ptr h ∗ rest h err)%I).

  Definition released x err h after :=
    after = h \/ (external_count outside h x = 0%nat /\ finalize x err h after).

  Lemma no_external_references h x :
    external_count outside h x = 0%nat -> no_incoming h x.
  Proof.
    rewrite /external_count. intros Hzero y d _ Hy Hedge.
    have Hin : x ∈ graph_incoming h by apply graph_incoming_spec; exists y, d.
    rewrite elem_of_multiplicity in Hin. lia.
  Qed.

  (* If the finalizer can also collect the complete object fact, it
     can retire the identity with no dangling graph edges or client roots. *)
  Lemma retire_last h roots x d :
    x ∉ roots -> external_count outside h x = 0%nat ->
    object_store γ h roots -∗ object_fact γ x 1 d ==∗
    object_store γ (<[x := None]> h) roots ∗ retired γ x.
  Proof.
    intros Hfree Hzero. by apply object_retire; last apply no_external_references.
  Qed.

  (* The finalizer sees no outstanding roots or incoming references
     for x. It receives the zero count, all other objects' counts and
     the interpreter state, and can change the graph before returning. *)
  Definition final_step dealloc x h roots err d : iProp Σ :=
    (⌜object_at h x d⌝ -∗
      ⌜x ∉ roots⌝ -∗ ⌜external_count outside h x = 0%nat⌝ -∗
      object_store γ h roots -∗ other_counts ptr outside h roots x -∗
      rest h err -∗ full_count (ptr x) 0 1 -∗
      WP call_ptr dealloc (ptr x)
        {{ _, ∃ after, ⌜finalize x err h after⌝ ∗ release_runtime after err }})%I.

  Definition deallocate_last dealloc : iProp Σ :=
    (□ ∀ x h roots err d, final_step dealloc x h roots err d)%I.

  (* The two continuations may share the rest of the runtime. Only the
     last mortal root transfers the zero word and the other objects'
     counts to a callback. The callback may reenter and change the heap. *)
  Lemma counted_release_cont dealloc x h roots (Q : iProp Σ) :
    let remaining := roots ∖ {[+ x +]} in
    root γ x -∗ object_store γ h roots -∗ physical_counts ptr outside h roots -∗
    upper_words ptr h -∗
    ((∀ d, ⌜object_at h x d⌝ -∗ ⌜x ∉ remaining⌝ -∗ ⌜external_count outside h x = 0%nat⌝ -∗
        object_store γ h remaining -∗ other_counts ptr outside h remaining x -∗
        full_count (ptr x) 0 1 -∗ WP call_ptr dealloc (ptr x) {{ _, Q }}) ∧
     (object_store γ h remaining -∗ physical_counts ptr outside h remaining -∗
       upper_words ptr h -∗ Q)) -∗
    can_release dealloc (ptr x) Q.
  Proof.
    simpl. iIntros "Hroot Hstore Hcounts Hupper Hnext".
    iDestruct (root_present with "Hstore Hroot") as %Hpresent.
    iDestruct (root_live with "Hstore Hroot") as %[d Hx].
    iDestruct (remove_count ptr outside h roots x d Hx with "Hcounts Hupper") as
      (n q [Hmatch Hq]) "(Hcount & Hothers & Hsplit)".
    set remaining := roots ∖ {[+ x +]}.
    have Hmult : multiplicity x roots = S (multiplicity x remaining).
    { rewrite /remaining multiplicity_difference multiplicity_singleton_eq.
      rewrite elem_of_multiplicity in Hpresent. lia. }
    rewrite Hmult Nat.add_succ_r in Hmatch.
    have Hwrite : immortal n = false -> q = 1%Qp.
    { destruct Hq as [->| ->]; done. }
    iExists n, q. iFrame "Hcount". iSplit; first by iPureIntro; split; [apply Hmatch|].

    destruct (decide (n = 1)) as [->|Hne].
    - have Hq' := Hwrite eq_refl. subst q.
      have Hlast := mortal_exact _ _ Hmatch ltac:(by change (1 < 2147483648)).
      rewrite Nat2Z.inj_succ in Hlast.
      have Hext : external_count outside h x = 0%nat by lia.
      have Hnone : x ∉ remaining. { rewrite elem_of_multiplicity. lia. }
      iIntros "Hzero".
      iMod (root_release with "Hstore Hroot") as "Hstore".
      iDestruct "Hnext" as "[Hfree _]".
      by iApply ("Hfree" $! d with "[] [] [] Hstore Hothers Hzero").
    - set m := if immortal n then n else n - 1.
      have Hm : count_matches (external_count outside h x + multiplicity x remaining)%nat m.
      { rewrite /m. destruct (immortal n) eqn:Hi.
        - apply immortal_sticky; first done. by rewrite /immortal bool_decide_eq_true in Hi.
        - by apply mortal_release. }
      have Hsat : n = max_int u32 -> m = n by rewrite /m; intros ->.
      have Hmrange : m ∈ u32.
      { destruct Hm as [Hrange _]. change (0 <= m <= max_int u32). lia. }
      iAssert (full_count (ptr x) m q ={⊤}=∗ Q)%I
        with "[Hsplit Hroot Hstore Hnext Hothers]" as "Hsurvive".
      { iIntros "Hcount".
        iDestruct ("Hsplit" $! m with "[] [] Hcount") as "[Hlow Hhigh]"; try done.
        iDestruct (restore_count ptr outside h remaining x d m Hx Hm with
          "Hothers Hlow Hhigh") as "[Hcounts Hupper]".
        iMod (root_release with "Hstore Hroot") as "Hstore". iModIntro.
        iDestruct "Hnext" as "[_ Hsurvive]".
        by iApply ("Hsurvive" with "Hstore Hcounts Hupper"). }
      rewrite /release_next /m. destruct (immortal n); first done.
      rewrite decide_False; last done. by rewrite (Hwrite eq_refl).
  Qed.

  (* A caller dropping one known reference only needs a finalizer for
     that object and state. A second live root rules out this case. *)
  Lemma counted_release_one dealloc p x h err :
    (∀ roots d, final_step dealloc x h roots err d) -∗
    counted_owned γ ptr p x -∗ release_runtime h err -∗
    can_release dealloc p (∃ after, ⌜released x err h after⌝ ∗ release_runtime after err).
  Proof.
    iIntros "Hfree [-> Hroot] Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Hrest)".
    iApply (counted_release_cont with "Hroot Hstore Hcounts Hupper").
    iSplit.
    - iIntros (d Hx Hnone Hext) "Hstore Hothers Hzero".
      iPoseProof ("Hfree" $! _ d with "[] [] [] Hstore Hothers Hrest Hzero") as "Hcall"; try done.
      iApply (wp_wand with "Hcall"). iIntros (v) "Hafter".
      iDestruct "Hafter" as (after Hfin) "Hw". iExists after. iFrame.
      iPureIntro. right. done.
    - iIntros "Hstore Hcounts Hupper". iExists h. iSplit; first by iPureIntro; left.
      iExists (roots ∖ {[+ x +]}). by iFrame.
  Qed.

  Lemma counted_release dealloc :
    deallocate_last dealloc -∗
    release_counts release_runtime (counted_owned γ ptr) released dealloc.
  Proof.
    iIntros "#Hfree !>" (p x h err _) "Hroot Hw".
    iApply (counted_release_one with "[] Hroot Hw").
    iIntros (roots d). by iApply "Hfree".
  Qed.

  Lemma wp_counted_release api xdec dec dealloc check :
    fntbl_entry api (impl_Py_DecRef xdec) -∗
    fntbl_entry xdec (impl_Py_XDECREF dec) -∗
    fntbl_entry dec (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗ deallocate_last dealloc -∗
    decref_spec release_runtime (counted_owned γ ptr) released api.
  Proof.
    iIntros "Ha Hx Hd Htest Hfree".
    iApply (wp_Py_DecRef with "Ha Hx Hd Htest [Hfree]").
    by iApply (counted_release with "Hfree").
  Qed.
End CountedRelease.
