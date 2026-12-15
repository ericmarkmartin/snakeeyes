From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Branch Stack Ssize BufferLayout.
From SnakeEyes.CPython Require Import GeometryCode BufferVectors BufferAxis BufferFields.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Notation axes_of := SnakeEyes.Runtime.BufferLayout.option_list.
Local Notation product := SnakeEyes.Runtime.BufferLayout.count.

Lemma product_reverse xs : product (rev xs) = product xs.
Proof.
  have Happ : ∀ a b, product (a ++ b) = product a * product b.
  { intros a b. induction a as [|x a IH]; unfold SnakeEyes.Runtime.BufferLayout.count in *; simpl in *; [lia|by rewrite IH Z.mul_assoc]. }
  induction xs as [|x xs IH]; first done.
  rewrite /= Happ IH. rewrite /product /=. ring.
Qed.

Lemma bounded_steps width xs limit :
  Forall (λ x, 0 <= x) xs -> 0 < width -> 0 < width * product xs <= limit ->
  safe_products limit width xs.
Proof.
  intros Hxs. revert width. induction Hxs as [|x xs Hx Hxs IH]; intros width Hwidth Htotal.
  - rewrite /product /= in Htotal. simpl. lia.
  - have Hcount : 1 <= product (x :: xs) by nia.
    split; first nia. split; first done.
    have Hrest : 0 < width * x * product xs <= limit.
    { by rewrite -Z.mul_assoc. }
    have Hnz : x <> 0 by intros ->; rewrite Z.mul_0_r Z.mul_0_l in Hrest; lia.
    apply IH; last done. apply Z.mul_pos_pos; lia.
Qed.

(* With a nonzero length all dimensions are positive, so the final
   length bounds every partial product in either traversal order. *)
Lemma contiguous_steps g order steps :
  valid_geometry g -> strides g = Some steps -> byte_count g <> 0 -> byte_count g ∈ i64 ->
  length (axes_of (shape g)) = dimensions g /\ length steps = dimensions g /\
  safe_products (max_int i64) (item_bytes g) (fastest order (axes_of (shape g))).
Proof.
  intros (Hnonneg & Hwidth & Hvalid) Hstrides Hnonzero Hfits.
  destruct (shape g) as [xs|]; last by destruct Hvalid as [H _]; congruence.
  destruct Hvalid as (Hlen & Hnz & Hxs & Hcount & Hsteps). rewrite Hstrides in Hsteps.
  split; first done. split; first exact (proj1 Hsteps).
  have Htotal : 0 < item_bytes g * product xs <= max_int i64.
  { rewrite -Hcount. destruct Hfits. lia. }
  rewrite /fastest. destruct (Z.eqb order f_order).
  - by apply bounded_steps.
  - apply bounded_steps; [by apply Forall_rev|done|by rewrite product_reverse].
Qed.

Lemma many_axes g :
  valid_geometry g -> (1 < dimensions g)%nat ->
  ∃ xs, shape g = Some xs /\ length xs = dimensions g.
Proof.
  intros [_ [_ Hvalid]] Hmany. destruct (shape g) as [xs|].
  - exists xs. split; [done|exact (proj1 Hvalid)].
  - destruct Hvalid as (_ & _ & [[H _]|H]); lia.
Qed.

Record contiguous_frame := ContiguousFrame {
  contiguous_arg : loc;
  contiguous_index : loc;
  contiguous_width : loc;
  contiguous_dim : loc;
}.

Definition contiguous_layout frame :=
  has_layout_loc (contiguous_arg frame) void* /\
  has_layout_loc (contiguous_index frame) (it_layout i32) /\
  has_layout_loc (contiguous_width frame) (it_layout i64) /\
  has_layout_loc (contiguous_dim frame) (it_layout i64).

Definition contiguous_order (up : bool) := if up then f_order else c_order.
Definition contiguous_body (up : bool) := if up then impl__IsFortranContiguous else impl__IsCContiguous.
Definition contiguous_blocks up frame :=
  subst_stmt [("view", val_of_loc (contiguous_arg frame)); ("i", val_of_loc (contiguous_index frame));
     ("sd", val_of_loc (contiguous_width frame)); ("dim", val_of_loc (contiguous_dim frame))]
    <$> f_code (contiguous_body up).

Ltac contiguous_lookup :=
  rewrite /contiguous_blocks lookup_fmap /contiguous_body;
  cbn [impl__IsCContiguous impl__IsFortranContiguous f_code];
  repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done.

Ltac contiguous_jump :=
  iApply wps_goto; [contiguous_lookup|iNext]; rewrite /subst_stmt /subst_l /subst /=.

(* The two generated functions have identical axis checks and exits. *)
Lemma common_contiguous_block up frame l :
  (l = "#4" \/ l = "#5" \/ l = "#7" \/ l = "#8") ->
  contiguous_blocks up frame !! l = contiguous_blocks false frame !! l.
Proof.
  intros [->|[->|[->| ->]]]; destruct up; try done;
    rewrite /contiguous_blocks !lookup_fmap /contiguous_body;
    cbn [impl__IsCContiguous impl__IsFortranContiguous f_code];
    repeat (rewrite lookup_insert_ne; last by discriminate);
    by rewrite !lookup_insert.
Qed.

Ltac common_jump :=
  iApply wps_goto;
    [rewrite common_contiguous_block; [contiguous_lookup|by intuition]
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition contiguous_empty frame p : iProp Σ :=
    (contiguous_arg frame ↦ val_of_loc p ∗ contiguous_index frame ↦|it_layout i32| ∗
      contiguous_width frame ↦|it_layout i64| ∗ contiguous_dim frame ↦|it_layout i64|)%I.

  Definition contiguous_run frame p kv sv : iProp Σ :=
    (contiguous_arg frame ↦ val_of_loc p ∗ contiguous_index frame ↦ kv ∗
     contiguous_width frame ↦ sv ∗ contiguous_dim frame ↦|it_layout i64|)%I.

  Definition contiguous_post frame (Φ : val -> iProp Σ) v : iProp Σ :=
    (contiguous_arg frame ↦|void*| ∗ contiguous_index frame ↦|it_layout i32| ∗
     contiguous_width frame ↦|it_layout i64| ∗ contiguous_dim frame ↦|it_layout i64| ∗ Φ v)%I.

  Definition flag_exit (R : iProp Σ) b (Φ : val -> iProp Σ) : iProp Σ :=
    (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z b)⌝ -∗ R -∗ Φ v)%I.

  Lemma wp_contiguous_frame up api p (Φ : val -> iProp Σ) :
    fntbl_entry api (contiguous_body up) -∗
    (∀ frame, ⌜contiguous_layout frame⌝ -∗ contiguous_empty frame p -∗
      WPs Goto "#0" {{ contiguous_blocks up frame, contiguous_post frame Φ }}) -∗
    WP Call (Val api) [Val p] {{ Φ }}.
  Proof.
    iIntros "Hapi Hbody".
    have Hargs : f_args (contiguous_body up) = [("view", void*)] by destruct up.
    have Hlocals : f_local_vars (contiguous_body up) =
      [("i", it_layout i32); ("sd", it_layout i64); ("dim", it_layout i64)] by destruct up.
    have Hinit : f_init (contiguous_body up) = "#0" by destruct up.
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|k [|s [|d [|? ?]]]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hk & Hs & Hd & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hk") as %Hk.
      iDestruct (heap_mapsto_layout_has_layout with "Hs") as %Hs.
      iDestruct (heap_mapsto_layout_has_layout with "Hd") as %Hd.
      set frame := ContiguousFrame a k s d.
      iExists (contiguous_post frame Φ). iSplitL.
      + iApply ("Hbody" $! frame with "[] [$Ha $Hk $Hs $Hd]"). iPureIntro. by repeat split.
      + iIntros (v) "(Ha & Hk & Hs & Hd & HΦ)". by iFrame.
  Qed.

  Lemma finish_contiguous frame p kv sv i width :
    contiguous_layout frame -> val_to_Z kv i32 = Some i -> val_to_Z sv i64 = Some width ->
    contiguous_run frame p kv sv -∗ contiguous_empty frame p.
  Proof.
    iIntros ((_ & Hk & Hs & _) Hkv Hsv) "(Ha & Hk & Hs & Hd)".
    iPoseProof (forget_int _ _ _ _ Hk Hkv with "Hk") as "Hk".
    iPoseProof (forget_int _ _ _ _ Hs Hsv with "Hs") as "Hs". by iFrame.
  Qed.

  Lemma return_contiguous blocks frame p R b Φ :
    contiguous_layout frame -> contiguous_empty frame p -∗ R -∗ flag_exit R b Φ -∗
    WPs Return (i2v (bool_to_Z b) i32) {{ blocks, contiguous_post frame Φ }}.
  Proof.
    iIntros ((Ha & _)) "(Ha & Hk & Hs & Hd) HR HΦ".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iFrame "Ha Hk Hs Hd". iApply ("HΦ" with "[] HR"). iPureIntro. apply i2v_bool_Some.
  Qed.
End Frame.
