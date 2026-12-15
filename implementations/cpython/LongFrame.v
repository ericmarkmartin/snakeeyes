From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Integer.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import LongCode.

Local Open Scope string_scope.

Record long_symbols := {
  long_overflow_cell : loc;
  long_type_cell : loc;
  long_integer_message : loc;
  long_filename : loc;
  long_overflow_message : loc;
  long_set_string : loc;
  long_feature : loc;
  long_type : loc;
  long_bad : loc;
  long_compact_value : loc;
  long_count : loc;
  long_compact : loc;
  long_sign : loc;
}.

Definition long_body env :=
  impl_PyLong_AsSsize_t (long_overflow_cell env) (long_type_cell env)
    (long_integer_message env) (long_filename env) (long_overflow_message env)
    (long_set_string env) (long_feature env) (long_type env) (long_bad env)
    (long_compact_value env) (long_count env) (long_compact env) (long_sign env).

Record long_frame := LongFrame {
  long_arg : loc;
  digit_index : loc;
  previous_word : loc;
  current_word : loc;
  long_local : loc;
  current_sign : loc;
}.

Definition long_frame_layout frame :=
  has_layout_loc (long_arg frame) void* /\
  has_layout_loc (digit_index frame) (it_layout i64) /\
  has_layout_loc (previous_word frame) (it_layout u64) /\
  has_layout_loc (current_word frame) (it_layout u64) /\
  has_layout_loc (long_local frame) void* /\
  has_layout_loc (current_sign frame) (it_layout i32).

Definition long_frame_blocks fn frame :=
  subst_stmt [("vv", val_of_loc (long_arg frame)); ("i", val_of_loc (digit_index frame));
              ("prev", val_of_loc (previous_word frame)); ("x", val_of_loc (current_word frame));
              ("v", val_of_loc (long_local frame)); ("sign", val_of_loc (current_sign frame))]
    <$> f_code fn.

Definition long_blocks env := long_frame_blocks (long_body env).

Ltac long_jump :=
  iApply wps_goto;
    [rewrite /long_blocks /long_frame_blocks lookup_fmap /long_body /impl_PyLong_AsSsize_t;
     cbn [f_code]; repeat (rewrite lookup_insert_ne; last by discriminate);
     rewrite lookup_insert; done
    |iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition long_locals frame : iProp Σ :=
    (digit_index frame ↦|it_layout i64| ∗ previous_word frame ↦|it_layout u64| ∗
     current_word frame ↦|it_layout u64| ∗ long_local frame ↦|void*| ∗
     current_sign frame ↦|it_layout i32|)%I.

  Definition long_stack frame : iProp Σ :=
    (long_arg frame ↦|void*| ∗ long_locals frame)%I.

  Definition long_post frame (Φ : val -> iProp Σ) v : iProp Σ :=
    (long_stack frame ∗ Φ v)%I.

  Lemma wp_long_frame fn f p (Φ : val -> iProp Σ) :
    f_args fn = [("vv", void*)] ->
    f_local_vars fn = [("i", it_layout i64); ("prev", it_layout u64); ("x", it_layout u64);
      ("v", void*); ("sign", it_layout i32)] -> f_init fn = "#0" ->
    fntbl_entry f fn -∗
    (∀ frame, ⌜long_frame_layout frame⌝ -∗
       long_arg frame ↦ val_of_loc p -∗ long_locals frame -∗
       WPs Goto "#0" {{ long_frame_blocks fn frame, long_post frame Φ }}) -∗
    WP call_ptr f p {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc f) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [apply val_of_loc_n_length|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|prev [|x [|v [|s [|? ?]]]]]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hi & Hprev & Hx & Hv & Hs & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hi") as %Hi.
      iDestruct (heap_mapsto_layout_has_layout with "Hprev") as %Hprev.
      iDestruct (heap_mapsto_layout_has_layout with "Hx") as %Hx.
      iDestruct (heap_mapsto_layout_has_layout with "Hv") as %Hv.
      iDestruct (heap_mapsto_layout_has_layout with "Hs") as %Hs.
      set frame := LongFrame a i prev x v s.
      iExists (long_post frame Φ). iSplitL.
      + iApply ("Hbody" $! frame with "[] Ha [$Hi $Hprev $Hx $Hv $Hs]").
        iPureIntro. by repeat split.
      + iIntros (r) "[(Ha & Hi & Hprev & Hx & Hv & Hs) HΦ]". by iFrame.
  Qed.

  (* The loop restores all borrowed digits before taking either exit.
     On overflow it resumes the real error block with the whole stack. *)
  Definition long_exit env frame n (Φ : val -> iProp Σ) : iProp Σ :=
    match as_ssize (max_int ssize_t) (Some n) with
    | Returned z => ∀ v, ⌜val_to_Z v i64 = Some (ssize_value z)⌝ -∗ Φ v
    | Raised _ => long_stack frame -∗
        WPs Goto "overflow" {{ long_blocks env frame, long_post frame Φ }}
    end%I.

  Lemma long_success env frame n Φ v :
    val_to_Z v i64 = Some n ->
    long_stack frame -∗ long_exit env frame n Φ -∗ long_post frame Φ v.
  Proof.
    iIntros (Hv) "Hstack Hexit".
    have Hn := val_to_Z_in_range _ _ _ Hv.
    destruct (as_ssize_fits (max_int ssize_t) n Hn) as (z & Hz & Hvalue).
    rewrite /long_exit Hz Hvalue. iFrame "Hstack". by iApply "Hexit".
  Qed.

  Lemma long_overflow env frame n Φ :
    as_ssize (max_int ssize_t) (Some n) = Raised SsizeOverflow ->
    long_stack frame -∗ long_exit env frame n Φ -∗
    WPs Goto "overflow" {{ long_blocks env frame, long_post frame Φ }}.
  Proof.
    intros Hoverflow. rewrite /long_exit Hoverflow. iIntros "Hstack Hexit". by iApply "Hexit".
  Qed.
End Frame.
