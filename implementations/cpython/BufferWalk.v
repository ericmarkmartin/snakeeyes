From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import BufferLayout.
From SnakeEyes.CPython Require Import BufferColumns.

Local Open Scope Z_scope.

Definition sub_head xs := List.hd (-1) (option_list xs).
Definition sub_tail (xs : option (list Z)) := List.tl <$> xs.
Definition address_step delta extra := if extra <? 0 then Direct delta else Indirect delta extra.
Definition sub_count (xs : option (list Z)) n :=
  match xs with None => True | Some ns => length ns = n end.
Definition signed_step step := delta_of step ∈ i64.

Lemma path_cons s ss x xs subs :
  path (s :: ss) (x :: xs) (option_list subs) =
    address_step (s * x) (sub_head subs) :: path ss xs (option_list (sub_tail subs)).
Proof. by destruct subs. Qed.

Lemma signed_delta delta extra :
  signed_step (address_step delta extra) -> delta ∈ i64.
Proof. rewrite /address_step. by destruct (extra <? 0). Qed.

Lemma traversal_lengths limit g indices :
  valid_indices limit g indices ->
  length indices = dimensions g /\ length (option_list (strides g)) = length indices /\
  sub_count (suboffsets g) (length indices).
Proof.
  intros [[_ [_ Hg]] [Hpath [Hi _]]]. apply Forall2_length in Hi.
  destruct (shape g) as [axes|].
  - destruct Hg as (Hlen & Hpos & _ & _ & Hg).
    destruct Hpath as [H|[ss Hss]]; first done. rewrite Hss in Hg |- *.
    destruct Hg as [Hsteps Hsubs]. rewrite /option_list in Hi. rewrite Hi Hlen -Hsteps.
    split; first done. split; first done. rewrite Hsteps. by destruct (suboffsets g).
  - destruct Hg as (Hsteps & Hsubs & _). rewrite Hsteps in Hpath |- *.
    destruct Hpath as [Hz|[ss Hss]]; last discriminate. by rewrite Hsubs Hi Hz.
Qed.

Section Path.
  Context `{!refinedcG Σ}.

  Lemma advance_sub R l i xs n :
    sub_count xs (S n) ->
    column_loan R l i 1 xs -∗
    ⌜sub_count (sub_tail xs) n⌝ ∗ column_loan R l (i + 1) 1 (sub_tail xs).
  Proof.
    intros Hcount. destruct xs as [[|x xs]|]; first discriminate.
    - iIntros "#Hcol". iSplit; first by iPureIntro; injection Hcount.
      by iApply (column_tail with "Hcol").
    - iIntros "#Hcol". by iSplit.
  Qed.

  Lemma walk_start k p steps target :
    walk k p steps target -∗ loc_in_bounds p 0.
  Proof. destruct steps; iIntros "[$ _]". Qed.

  (* The intermediate pointer cell and the final byte can lie in
     different allocations. Each indirect step borrows just its cell. *)
  Definition pointer_hop k p extra next : iProp Σ :=
    if extra <? 0 then ⌜next = p⌝%I
    else (∃ v r, ⌜has_layout_loc p void* ∧ val_to_loc v = Some r ∧ next = (r +ₗ extra)⌝ ∗
         p ↦{k} v ∗ loc_in_bounds r 0 ∗ loc_in_bounds next 0)%I.

  Lemma open_walk k p delta extra steps target :
    walk k p (address_step delta extra :: steps) target -∗
    ∃ next, loc_in_bounds (p +ₗ delta) 0 ∗ pointer_hop k (p +ₗ delta) extra next ∗
      walk k next steps target ∗
      (pointer_hop k (p +ₗ delta) extra next -∗ walk k next steps target -∗
        walk k p (address_step delta extra :: steps) target).
  Proof.
    rewrite /address_step /pointer_hop. destruct (extra <? 0).
    - iIntros "[#Hp Hrest]". iDestruct (walk_start with "Hrest") as "#Hb".
      iExists (p +ₗ delta). iFrame "Hb Hrest". iSplit; first done.
      iIntros "_ Hrest". by iFrame "Hp Hrest".
    - iIntros "[#Hp Hhop]". iDestruct "Hhop" as (v r [Hl Hv]) "(Hcell & #Hr & Hrest)".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hcell") as "#Hb".
      iDestruct (walk_start with "Hrest") as "#Hnext".
      iExists (r +ₗ extra). iSplit; first done. iSplitL "Hcell".
      + iExists v, r. by iFrame "Hcell Hr Hnext".
      + iFrame "Hrest". iDestruct 1 as (u q (Hlayout & Hu & Heq)) "(Hcell & Hq & _)". iIntros "Hrest".
        iEval (rewrite Heq) in "Hrest". iSplit; first done. iExists u, q. by iFrame.
  Qed.
End Path.
