From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import LongCode LongHashCode LongValue.

Local Open Scope string_scope.

(* NumericCasts keeps the original runtime casts. WordViews names the
   checked signed/unsigned specialization, including its two helpers. *)
Inductive hash_casts := NumericCasts | WordViews.

Record long_hash_symbols := {
  lh_compact_value : loc;
  lh_count : loc;
  lh_compact : loc;
  lh_sign : loc;
  lh_signed : loc;
  lh_word : loc
}.

Definition long_hash_body env casts :=
  match casts with
  | NumericCasts => impl_long_hash (lh_compact_value env) (lh_count env)
      (lh_compact env) (lh_sign env)
  | WordViews => impl_snakeeyes_long_hash (lh_compact_value env) (lh_count env)
      (lh_compact env) (lh_sign env) (lh_signed env) (lh_word env)
  end.

Definition long_hash_supported casts tag :=
  match casts with
  | NumericCasts => 0 <= digit_sign tag
  | WordViews => True
  end.

Record long_hash_frame := LongHashFrame {
  lh_v : loc;
  lh_i : loc;
  lh_x : loc;
  lh_s : loc
}.

Definition lh_layout f :=
  has_layout_loc (lh_v f) void* /\
  has_layout_loc (lh_i f) (it_layout i64) /\
  has_layout_loc (lh_x f) (it_layout u64) /\
  has_layout_loc (lh_s f) (it_layout i32).

Definition lh_fn_blocks fn f :=
  subst_stmt [("v", val_of_loc (lh_v f)); ("i", val_of_loc (lh_i f));
              ("x", val_of_loc (lh_x f)); ("sign", val_of_loc (lh_s f))] <$> f_code fn.
Definition lh_blocks env casts := lh_fn_blocks (long_hash_body env casts).

(* Both extracted bodies have the same loop and branch labels. *)
Ltac lh_jump casts :=
  iApply wps_goto; [destruct casts; reflexivity|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition lh_locals f : iProp Σ :=
    (lh_i f ↦|it_layout i64| ∗ lh_x f ↦|it_layout u64| ∗ lh_s f ↦|it_layout i32|)%I.

  Definition lh_post f (Φ : val -> iProp Σ) r : iProp Σ :=
    (lh_v f ↦|void*| ∗ lh_locals f ∗ Φ r)%I.

  Lemma wp_long_hash_frame fn api p (Φ : val -> iProp Σ) :
    f_args fn = [("v", void*)] ->
    f_local_vars fn = [("i", it_layout i64); ("x", it_layout u64); ("sign", it_layout i32)] ->
    f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ f, ⌜lh_layout f⌝ -∗ lh_v f ↦ val_of_loc p -∗ lh_locals f -∗
      WPs Goto "#0" {{ lh_fn_blocks fn f, lh_post f Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? xs ? Ha Hxs]; subst. inversion Hxs; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|x [|s [|? ?]]]]; try discriminate.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hi & Hx & Hs & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hi") as %Hi.
      iDestruct (heap_mapsto_layout_has_layout with "Hx") as %Hx.
      iDestruct (heap_mapsto_layout_has_layout with "Hs") as %Hs.
      set f := LongHashFrame a i x s.
      iExists (lh_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] Ha [$Hi $Hx $Hs]"). iPureIntro. by repeat split.
      + iIntros (r) "(Ha & (Hi & Hx & Hs) & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
