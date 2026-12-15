From Stdlib Require Import Strings.Ascii Strings.String.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Integer Errors.
From SnakeEyes.CAPI Require Import Unary Binary CString Integer Errors.
From SnakeEyes.CPython Require Import LongFrame LongDispatch.

Local Open Scope string_scope.

Definition conversion_message why : list Z :=
  (λ c, Z.of_N (Ascii.N_of_ascii c)) <$> String.list_ascii_of_string
    (match why with
     | IntegerRequired => "an integer is required"
     | SsizeOverflow => "Python int too large to convert to C ssize_t"
     end).

Definition conversion_cell env why :=
  match why with IntegerRequired => long_type_cell env | SsizeOverflow => long_overflow_cell env end.

Definition conversion_literal env why :=
  match why with
  | IntegerRequired => long_integer_message env
  | SsizeOverflow => long_overflow_message env
  end.

Definition conversion_failure env why :=
  Call (Val (long_set_string env))
    [(use{PtrOp} (Val (conversion_cell env why)))%E; AddrOf (Val (conversion_literal env why))].

Definition conversion_raise {W O E} (model : error_model W O E) (classes : conversion_error -> O) why :=
  set_string model (classes why) (conversion_message why).

Section Access.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable payload : W -> O -> option Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition long_access : iProp Σ :=
    (□ ∀ p o w, long_view (receiver p o ∗ runtime w None) p (payload w o))%I.
End Access.

Section Conversion.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : error_model W O E.
  Variable classes : conversion_error -> O.
  Variable payload : W -> O -> option Z.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Local Notation raise := (conversion_raise model classes).
  Local Notation result := (as_ssize_post payload raise runtime receiver).

  (* The global pointer, literal bytes and borrowed class reference are
     separated from the state passed to PyErr_SetString. Its postcondition
     restores these resources for the new world and pending exception. *)
  Definition long_globals env : iProp Σ :=
    (□ ∀ why w, runtime w None -∗ ∃ q p,
      ⌜has_layout_loc (conversion_cell env why) void* /\
         class_valid (exceptions model) w (classes why)⌝ ∗
      conversion_cell env why ↦{q} val_of_loc p ∗
      receiver p (classes why) ∗ cstring (conversion_literal env why) (conversion_message why) ∗
      inner w None ∗
      (∀ e after, conversion_cell env why ↦{q} val_of_loc p -∗
        receiver p (classes why) -∗ cstring (conversion_literal env why) (conversion_message why) -∗
        inner after (Some e) -∗ runtime after (Some e)))%I.

  Lemma wp_conversion_failure env why w :
    long_globals env -∗ set_string_spec model inner receiver (long_set_string env) -∗
    runtime w None -∗
    WP conversion_failure env why {{ _, raised_post runtime (raise why w) }}.
  Proof.
    iIntros "#Hglobals #Hset Hw".
    iDestruct ("Hglobals" $! why w with "Hw") as (q p [Hlayout Hvalid]) "(Hcell & Hp & Hbytes & Hw & Hclose)".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    iApply (wp_wand with "(Hset [] Hp Hbytes Hw)"); first done.
    iIntros (v) "(Hp & Hbytes & Hraised)". iDestruct "Hraised" as (e after He) "Hw".
    iExists e, after. iSplit; first done. by iApply ("Hclose" with "Hcell Hp Hbytes Hw").
  Qed.

  Definition error_block why : string :=
    match why with IntegerRequired => "#18" | SsizeOverflow => "overflow" end.

  Lemma wps_long_error_for (argument : loc -> O -> iProp Σ) env frame why p o w :
    as_ssize (max_int ssize_t) (payload w o) = Raised why ->
    long_globals env -∗ set_string_spec model inner receiver (long_set_string env) -∗
    argument p o -∗ runtime w None -∗ long_stack frame -∗
    WPs Goto (error_block why) {{ long_blocks env frame, long_post frame (as_ssize_post payload raise runtime argument p o w) }}.
  Proof.
    iIntros (Hraise) "#Hglobals #Hset Hp Hw Hstack".
    iPoseProof (wp_conversion_failure env why w with "Hglobals Hset Hw") as "Hcall".
    destruct why; long_jump; wps_bind.
    all: iApply (wp_wand with "Hcall"); iIntros (v) "Hraised";
      iApply wps_exprs; iApply step_fupd_intro; first done.
    all: iModIntro; wps_bind; wp_bind;
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]; iNext;
      iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]; iNext;
      iApply wps_return; rewrite /long_post /as_ssize_post Hraise; by iFrame.
  Qed.

  Lemma wps_long_error env frame why p o w :
    as_ssize (max_int ssize_t) (payload w o) = Raised why ->
    long_globals env -∗ set_string_spec model inner receiver (long_set_string env) -∗
    receiver p o -∗ runtime w None -∗ long_stack frame -∗
    WPs Goto (error_block why) {{ long_blocks env frame, long_post frame (result p o w) }}.
  Proof. exact (wps_long_error_for receiver env frame why p o w). Qed.

  Lemma integer_overflow_reason n why :
    as_ssize (max_int ssize_t) (Some n) = Raised why -> why = SsizeOverflow.
  Proof.
    rewrite /as_ssize. destruct (Z_le_dec _ _), (Z_le_dec n (max_int ssize_t)); congruence.
  Qed.

  (* A returned integer may carry an owned reference while the class
     cells passed to PyErr_SetString only lend their references. *)
  Theorem wp_PyLong_AsSsize_t_for (argument : loc -> O -> iProp Σ) env f :
    fntbl_entry f (long_body env) -∗ long_entries env -∗ long_access payload runtime argument -∗
    long_globals env -∗ set_string_spec model inner receiver (long_set_string env) -∗
    as_ssize_spec payload raise runtime argument f.
  Proof.
    iIntros "#Hfn #Hentries #Haccess #Hglobals #Hset !>" (p o w) "Hp Hw".
    iPoseProof ("Haccess" $! p o w) as "Hview".
    iApply (wp_long_dispatch _ _ _ _ (payload w o)
      with "Hfn Hentries Hview [$Hp $Hw]").
    iIntros (frame) "[Hp Hw]". destruct (payload w o) as [n|] eqn:Hpayload.
    - rewrite /conversion_exit /long_exit.
      destruct (as_ssize (max_int ssize_t) (Some n)) as [z|why] eqn:Hresult.
      + iIntros (v Hv). rewrite /as_ssize_post Hpayload Hresult. by iFrame.
      + have Heq := integer_overflow_reason _ _ Hresult. subst why.
        iIntros "Hstack". iApply (wps_long_error_for argument _ _ SsizeOverflow with "Hglobals Hset Hp Hw Hstack").
        by rewrite Hpayload.
    - iIntros "Hstack". iApply (wps_long_error_for argument _ _ IntegerRequired with "Hglobals Hset Hp Hw Hstack").
      by rewrite Hpayload.
  Qed.

  Theorem wp_PyLong_AsSsize_t env f :
    fntbl_entry f (long_body env) -∗ long_entries env -∗ long_access payload runtime receiver -∗
    long_globals env -∗ set_string_spec model inner receiver (long_set_string env) -∗
    as_ssize_spec payload raise runtime receiver f.
  Proof. exact (wp_PyLong_AsSsize_t_for receiver env f). Qed.

  (* A known in-range value requires neither exception globals nor a
     function-table entry or contract for PyErr_SetString. *)
  Lemma wp_PyLong_fits env f p o w n :
    payload w o = Some n -> n ∈ i64 ->
    fntbl_entry f (long_body env) -∗ long_entries env -∗ long_access payload runtime receiver -∗
    receiver p o -∗ runtime w None -∗
    WP call_ptr f p {{ v, ⌜val_to_Z v i64 = Some n⌝ ∗ receiver p o ∗ runtime w None }}.
  Proof.
    iIntros (Hpayload Hn) "Hfn Hentries #Haccess Hp Hw".
    iPoseProof ("Haccess" $! p o w) as "Hview".
    iApply (wp_long_dispatch _ _ _ _ (payload w o)
      with "Hfn Hentries Hview [$Hp $Hw]").
    destruct (as_ssize_fits (max_int ssize_t) n Hn) as (z & Hz & Hvalue).
    iIntros (frame) "[Hp Hw]". rewrite Hpayload /conversion_exit /long_exit Hz Hvalue.
    iIntros (v Hv). by iFrame.
  Qed.
End Conversion.
