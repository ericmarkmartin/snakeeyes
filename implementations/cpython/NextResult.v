From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Iteration.
From SnakeEyes.CAPI Require Import Unary Reference Iteration.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers Thread NextError.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition next_blocks env (a result tmp : loc) :=
  subst_stmt [("iter", val_of_loc a); ("result", val_of_loc result);
    ("tstate", val_of_loc tmp)] <$> f_code (next_body env).

Definition null_outcome {O E} (err : option E) : api_result (option O) E :=
  if err is Some e then Raised e else Returned None.

Ltac next_jump :=
  iApply wps_goto; [by rewrite /next_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition next_stack a result tmp (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ result ↦|void*| ∗ tmp ↦|void*| ∗ Φ v)%I.

  Lemma wp_next_frame env api p Φ :
    fntbl_entry api (next_body env) -∗
    (∀ a result tmp, ⌜has_layout_loc a void*⌝ -∗ a ↦ val_of_loc p -∗
      result ↦|void*| -∗ tmp ↦|void*| -∗
      WPs Goto "#0" {{ next_blocks env a result tmp, next_stack a result tmp Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|result [|tmp [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hresult & Htmp & _)".
      iExists (next_stack a result tmp Φ). iSplitL.
      + by iApply ("Hbody" with "[] Ha Hresult Htmp").
      + iIntros (v) "(Ha & Hresult & Htmp & HΦ)". by iFrame.
  Qed.

  Lemma wps_next_return env a result tmp v p Φ :
    has_layout_loc result void* -> val_to_loc v = Some p ->
    a ↦|void*| -∗ result ↦ v -∗ tmp ↦|void*| -∗ Φ v -∗
    WPs Goto "#1" {{ next_blocks env a result tmp, next_stack a result tmp Φ }}.
  Proof.
    iIntros (Hr Hv) "Ha Hr Htmp HΦ". next_jump. wps_bind.
    iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iApply wps_return. iFrame "Ha Htmp HΦ".
    by iApply (forget_reference _ _ _ Hr Hv with "Hr").
  Qed.
End Frame.

Section Result.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable advance : O -> W -> api_result (option O) E -> W -> Prop.
  Variable is_stop : E -> bool.
  Variable release_stop : E -> W -> W -> Prop.
  Variable env : next_symbols.

  Local Notation post := (next_post runtime receiver owned advance is_stop release_stop).
  Local Notation errors := (next_errors runtime exception_type is_stop release_stop env).

  Lemma wps_next_null a result tmp p x w v err pending :
    has_layout_loc result void* -> val_to_loc v = Some NULL_loc ->
    advance x w (null_outcome err) pending ->
    errors -∗ a ↦|void*| -∗ result ↦ v -∗ tmp ↦|void*| -∗
    receiver p x -∗ runtime pending err -∗
    WPs Goto "#2" {{ next_blocks env a result tmp, next_stack a result tmp (post p x w) }}.
  Proof.
    iIntros (Hr Hv Hadvance) "#Herrors Ha Hr Htmp Hp Hw".
    iPoseProof "Herrors" as "(#Hget & _ & _ & _ & _ & #Hclear)".
    next_jump.
    iApply (wps_get_thread with "Hget Hw Htmp"). iIntros (Htmp) "Htmp Hw".
    iPoseProof (read_stop_condition _ _ _ _ env tmp pending err Htmp with "Herrors") as "#Htest".
    wps_bind. iApply ("Htest" with "[$Htmp $Hw]"). iIntros (flag Hflag) "[Htmp Hw]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hflag).
    destruct err as [e|]; first rewrite /clear_on_stop /=.
    - destruct (is_stop e) eqn:Hmatch.
      + next_jump. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Htmp with "Htmp"). iIntros "Htmp".
        iPoseProof ("Hclear" $! pending e with "[] Hw") as "Hcall"; first done.
        iApply (wp_wand with "Hcall"). iIntros (ignored) "Hafter".
        iDestruct "Hafter" as (after Hrelease) "Hw".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        iApply (wps_next_return _ _ _ _ _ _ _ Hr Hv with "Ha Hr [Htmp]").
        { by iApply (forget_pointer with "Htmp"). }
        iFrame "Hp". iExists None, None, after. iFrame.
        iSplit; last done. iPureIntro. by eapply NextStop.
      + next_jump.
        iApply (wps_next_return _ _ _ _ _ _ _ Hr Hv with "Ha Hr [Htmp]").
        { by iApply (forget_pointer with "Htmp"). }
        iFrame "Hp". iExists None, (Some e), pending. iFrame.
        iSplit; last done. iPureIntro. by apply NextError.
    - next_jump.
      iApply (wps_next_return _ _ _ _ _ _ _ Hr Hv with "Ha Hr [Htmp]").
      { by iApply (forget_pointer with "Htmp"). }
      iFrame "Hp". iExists None, None, pending. iFrame.
      iSplit; last done. iPureIntro. by apply NextReturn.
  Qed.

  Definition next_branch (result : loc) :=
    IfS (IntOp i32) (Some "#1")
      (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val result))%E (Val NULL_loc))
      (Goto "#2") (Goto "#5").

  Local Lemma wps_store_null a result tmp p x w v err pending :
    val_to_loc v = Some NULL_loc -> advance x w (null_outcome err) pending ->
    errors -∗ a ↦|void*| -∗ result ↦|void*| -∗ tmp ↦|void*| -∗
    receiver p x -∗ runtime pending err -∗
    WPs (Val result <-{PtrOp} Val v; next_branch result)
      {{ next_blocks env a result tmp, next_stack a result tmp (post p x w) }}.
  Proof.
    iIntros (Hv Hadvance) "Herrors Ha Hr Htmp Hp Hw".
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length _ (ex_intro _ _ Hv)).
    iIntros (Hr) "Hr". rewrite /next_branch. wps_bind. wp_bind.
    iApply (wp_reference_load _ _ _ _ Hr Hv with "Hr"). iIntros "Hr".
    iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    by iApply (wps_next_null with "Herrors Ha Hr Htmp Hp Hw").
  Qed.

  (* This is the raw tp_iternext result. Either a new strong reference
     or a null pointer carrying the slot's actual pending indicator. *)
  Definition next_value out after v : iProp Σ :=
    match out with
    | Returned (Some item) => ∃ r, ⌜val_to_loc v = Some r /\ r.2 <> 0⌝ ∗
        loc_in_bounds r 0 ∗ owned r item ∗ runtime after None
    | Returned None => ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after None
    | Raised e => ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after (Some e)
    end%I.

  Lemma wps_next_result a result tmp p x w v out after :
    advance x w out after -> errors -∗
    a ↦|void*| -∗ result ↦|void*| -∗ tmp ↦|void*| -∗
    receiver p x -∗ next_value out after v -∗
    WPs (Val result <-{PtrOp} Val v; next_branch result)
      {{ next_blocks env a result tmp, next_stack a result tmp (post p x w) }}.
  Proof.
    iIntros (Hadvance) "Herrors Ha Hr Htmp Hp Hvalue". destruct out as [[item|]|e].
    - iDestruct "Hvalue" as (r [Hv Hnz]) "(#Hbounds & Href & Hw)".
      destruct (val_of_to_loc _ _ Hv) as [->|[-> ->]]; last done.
      iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
      iIntros (Hr) "Hr". rewrite /next_branch. wps_bind. wp_bind.
      iPoseProof (read_local result r Hr) as "#Hread".
      iApply ("Hread" with "Hr"). iIntros "Hr".
      iApply (wp_test_nonnull with "Hbounds"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      next_jump. iApply (wps_next_return _ _ _ _ _ _ _ Hr Hv with "Ha Hr Htmp").
      iFrame "Hp". iExists (Some item), None, after. iFrame "Hw".
      iSplit; first by iPureIntro; apply NextReturn. iExists r. by iFrame.
    - iDestruct "Hvalue" as "[%Hv Hw]".
      by iApply (wps_store_null _ _ _ _ _ _ _ None after Hv Hadvance
        with "Herrors Ha Hr Htmp Hp Hw").
    - iDestruct "Hvalue" as "[%Hv Hw]".
      by iApply (wps_store_null _ _ _ _ _ _ _ (Some e) after Hv Hadvance
        with "Herrors Ha Hr Htmp Hp Hw").
  Qed.
End Result.
