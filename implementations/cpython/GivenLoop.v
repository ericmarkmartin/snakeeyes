From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Ssize.
From SnakeEyes.CPython Require Import Fields TruthOps Probe TypeOps GivenFields GivenDispatch.

Local Open Scope string_scope.

Section Loop.
  Context `{!refinedcG Σ}.

  (* A target tuple is indexed directly. Each pair records the child
     pointer and the result of testing that child against [p]. The tuple
     cell is returned before making the recursive call. *)
  Fixpoint group_reads (R : iProp Σ) f p q i (items : list (loc * bool)) : iProp Σ :=
    match items with
    | [] => True
    | (child, hit) :: tail =>
        □ (R -∗ tuple_entry q i child ∗ (tuple_entry q i child -∗ R)) ∗
        reads_flag R (call_pair f p child) hit ∗ group_reads R f p q (i + 1)%Z tail
    end%I.

  Global Instance persistent_group_reads R f p q i items :
    Persistent (group_reads R f p q i items).
  Proof. revert i. induction items as [|[? ?] tail IH]; intros i; simpl; apply _. Qed.

  Definition group_layout frame :=
    has_layout_loc (item_index frame) (it_layout i64) /\
    has_layout_loc (item_count frame) (it_layout i64).

  Lemma wps_group_test env f frame iv nv i n (Φ : val -> iProp Σ) :
    group_layout frame -> val_to_Z iv i64 = Some i -> val_to_Z nv i64 = Some n ->
    item_index frame ↦ iv -∗ item_count frame ↦ nv -∗
    (item_index frame ↦ iv -∗ item_count frame ↦ nv -∗
       WPs Goto (if bool_decide (i < n) then "#11" else "#12")
         {{ given_blocks env f frame, Φ }}) -∗
    WPs Goto "#10" {{ given_blocks env f frame, Φ }}.
  Proof.
    iIntros ([Hindex Hcount] Hi Hn) "Hi Hn Hnext". given_jump. wps_bind.
    wp_bind. iApply (wp_int_local _ _ _ _ _ Hindex Hi with "Hi"). iIntros "Hi".
    wp_bind. iApply (wp_int_local _ _ _ _ _ Hcount Hn with "Hn"). iIntros "Hn".
    iApply (wp_order _ _ _ i n false); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (i < n)); by iApply ("Hnext" with "Hi Hn").
  Qed.

  Lemma wps_group_advance env f frame iv i n (Φ : val -> iProp Σ) :
    group_layout frame -> val_to_Z iv i64 = Some i -> i < n -> n ∈ i64 ->
    item_index frame ↦ iv -∗
    (∀ u, ⌜val_to_Z u i64 = Some (i + 1)%Z⌝ -∗ item_index frame ↦ u -∗
       WPs Goto "#10" {{ given_blocks env f frame, Φ }}) -∗
    WPs Goto "#15" {{ given_blocks env f frame, Φ }}.
  Proof.
    iIntros ([Hindex _] Hi Hlt Hn) "Hi Hnext".
    given_jump. given_jump. given_jump.
    by iApply (wps_increment _ _ _ _ _ _ _ Hindex Hi Hlt Hn with "Hi Hnext").
  Qed.

  Lemma wps_group_return env f frame p q iv i nv n b R (Φ : val -> iProp Σ) :
    given_layout frame -> group_layout frame ->
    val_to_Z iv i64 = Some i -> val_to_Z nv i64 = Some n ->
    given_args frame p q -∗ item_index frame ↦ iv -∗ item_count frame ↦ nv -∗ R -∗
    (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z b)⌝ -∗ R -∗ Φ v) -∗
    WPs Return (i2v (bool_to_Z b) i32) {{ given_blocks env f frame, given_post frame Φ }}.
  Proof.
    iIntros (Hlayout [Hindex Hcount] Hi Hn) "Hargs Hi Hn HR HΦ".
    iApply wps_return. iApply (given_done _ _ _ _ _ Hlayout with "Hargs [Hi Hn]").
    - iSplitL "Hi"; first by iApply (forget_int _ _ _ _ Hindex Hi with "Hi").
      by iApply (forget_int _ _ _ _ Hcount Hn with "Hn").
    - iApply ("HΦ" with "[] HR"). iPureIntro. apply i2v_bool_Some.
  Qed.

  Lemma wps_group_item env f frame p q child hit iv i R Φ :
    given_layout frame -> group_layout frame -> val_to_Z iv i64 = Some i ->
    (□ (R -∗ tuple_entry q i child ∗ (tuple_entry q i child -∗ R))) -∗
    reads_flag R (call_pair f p child) hit -∗
    given_args frame p q -∗ item_index frame ↦ iv -∗ R -∗
    (given_args frame p q -∗ item_index frame ↦ iv -∗ R -∗
      WPs Goto (if hit then "#14" else "#15") {{ given_blocks env f frame, Φ }}) -∗
    WPs Goto "#11" {{ given_blocks env f frame, Φ }}.
  Proof.
    iIntros ([Ha Hb] [Hindex _] Hi) "#Haccess #Hcheck [Ha Hb] Hi HR Hnext".
    given_jump. wps_bind. iApply wp_call_bind. iApply @wp_value.
    iApply (read_local _ _ Ha with "Ha"). iIntros "Ha".
    iDestruct ("Haccess" with "HR") as "[Hcell Hclose]".
    iPoseProof (read_tuple_item _ _ q iv i child Hb Hindex Hi) as "#Hitem".
    iApply ("Hitem" with "[$Hb $Hi $Hcell]"). iIntros "(Hb & Hi & Hcell)".
    iApply ("Hcheck" with "(Hclose Hcell)"). iIntros (v Hv) "HR".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    destruct hit; by iApply ("Hnext" with "[$Ha $Hb] Hi HR").
  Qed.

  (* A true child short-circuits the loop. Otherwise the index is still
     below the representable tuple length, so the increment is safe. *)
  Lemma wps_group_loop env f frame p q items iv i nv n R (Φ : val -> iProp Σ) :
    given_layout frame -> group_layout frame ->
    val_to_Z iv i64 = Some i -> val_to_Z nv i64 = Some n ->
    n = (i + Z.of_nat (length items))%Z ->
    group_reads R f p q i items -∗ given_args frame p q -∗
    item_index frame ↦ iv -∗ item_count frame ↦ nv -∗ R -∗
    (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z (existsb snd items))⌝ -∗ R -∗ Φ v) -∗
    WPs Goto "#10" {{ given_blocks env f frame, given_post frame Φ }}.
  Proof.
    revert iv i. induction items as [|[child hit] tail IH].
    all: intros iv i Hlayout Hvars Hi Hn Hlen;
      iIntros "#Hreads Hargs Hi Hn HR HΦ";
      iApply (wps_group_test _ _ _ _ _ _ _ _ Hvars Hi Hn with "Hi Hn");
      iIntros "Hi Hn".
    - rewrite bool_decide_false; last by simpl in Hlen; lia. given_jump.
      by iApply (wps_group_return _ _ _ _ _ _ _ _ _ false _ _ Hlayout Hvars Hi Hn
        with "Hargs Hi Hn HR HΦ").
    - have Hlt : i < n by rewrite length_cons Nat2Z.inj_succ in Hlen; lia.
      rewrite bool_decide_true; last done.
      iDestruct "Hreads" as "(#Hitem & #Hchild & #Htail)".
      iApply (wps_group_item _ _ _ _ _ _ _ _ _ _ _ Hlayout Hvars Hi
        with "Hitem Hchild Hargs Hi HR").
      iIntros "Hargs Hi HR". destruct hit.
      + given_jump.
        by iApply (wps_group_return _ _ _ _ _ _ _ _ _ true _ _ Hlayout Hvars Hi Hn
          with "Hargs Hi Hn HR HΦ").
      + iApply (wps_group_advance _ _ _ _ _ _ _ Hvars Hi Hlt
          (val_to_Z_in_range _ _ _ Hn) with "Hi").
        iIntros (u Hu) "Hi".
        iApply (IH u (i + 1)%Z Hlayout Hvars Hu Hn with "Htail Hargs Hi Hn HR HΦ").
        rewrite length_cons Nat2Z.inj_succ in Hlen. lia.
  Qed.
End Loop.
