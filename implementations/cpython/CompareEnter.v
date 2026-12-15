From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls.
From SnakeEyes.CAPI Require Import Unary Binary Stack CString.
From SnakeEyes.CPython Require Import Fields Thread TruthDispatch GivenFields Probe
  BufferRequest CompareFrame CompareIdentity.

Local Open Scope string_scope.

Section Enter.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable env : compare_symbols.
  Variable t : loc.
  Variable entered : iProp Σ.

  Definition cmp_inputs : iProp Σ :=
    (□ ∀ p q x y w, receiver p x -∗ receiver q y -∗ runtime w None -∗
      loc_in_bounds p 0 ∗ loc_in_bounds q 0)%I.

  Lemma cmp_identity_inputs :
    compare_identity model runtime receiver -∗ cmp_inputs.
  Proof.
    iIntros "#Hid !>" (p q x y w) "Hp Hq Hw".
    iDestruct ("Hid" $! p q x y w) as "(#Hvp & #Hvq & _)".
    iAssert (loc_in_bounds p 0) as "#Hbp".
    { iDestruct ("Hvp" with "[$Hp $Hq $Hw]") as "[$ _]". }
    iFrame "Hbp". iDestruct ("Hvq" with "[$Hp $Hq $Hw]") as "[$ _]".
  Qed.

  (* The inner runtime can track the decremented recursion budget.
     A successful entry produces a token to balance on both exits. *)
  Definition cmp_depth w v : iProp Σ :=
    (∃ n, ⌜val_to_Z v i32 = Some n⌝ ∗
      if bool_decide (n ≠ 0)
      then ∃ e after, ⌜enter_comparison model w (Raised e) after⌝ ∗ runtime after (Some e)
      else ∃ mid, ⌜enter_comparison model w (Returned tt) mid⌝ ∗ entered ∗ nested mid None)%I.

  Definition cmp_enter_spec : iProp Σ :=
    (□ ∀ w, runtime w None -∗ ∃ q,
      let message := cstring_fraction (cmp_context env) q (abstract_bytes " in comparison") in
      message ∗ (message -∗ WP call_pair (cmp_enter env) t (cmp_context env) {{ cmp_depth w }}))%I.

  Definition cmp_leave_spec : iProp Σ :=
    (□ ∀ w err, entered -∗ nested w err -∗
      WP call_ptr (cmp_leave env) t {{ _, runtime w err }})%I.

  Lemma wps_cmp_enter f p q i op w (Φ : val -> iProp Σ) :
    cf_layout void* f -> val_to_Z i i32 = Some (comparison_code op) ->
    thread_get runtime (cmp_thread env) t -∗ cmp_enter_spec -∗
    loc_in_bounds p 0 -∗ loc_in_bounds q 0 -∗ runtime w None -∗
    cf_args f p q i -∗ cf_result f ↦|void*| -∗ cf_extra f ↦|void*| -∗
    ((∀ e after, ⌜enter_comparison model w (Raised e) after⌝ -∗ runtime after (Some e) -∗
      Φ (val_of_loc NULL_loc)) ∧
    (∀ mid, ⌜enter_comparison model w (Returned tt) mid⌝ -∗ entered -∗ nested mid None -∗
      cf_args f p q i -∗ cf_result f ↦|void*| -∗ cf_extra f ↦ val_of_loc t -∗
      WPs Goto "#2" {{ cmp_blocks env f, cf_post void* f Φ }})) -∗
    WPs Goto "#0" {{ cmp_blocks env f, cf_post void* f Φ }}.
  Proof.
    iIntros (Hl Hi) "#Hget #Henter #Hbp #Hbq Hw (Ha & Hb & Hc) Hr Ht Hnext".
    have [Ha [Hb _]] := Hl.
    compare_jump. iApply (wps_get_thread with "Hget Hw Ht"). iIntros (Ht) "Ht Hw".
    wps_bind. iPoseProof (read_null_pair _ _ _ _ Ha Hb with "Hbp Hbq") as "#Htest".
    iApply ("Htest" with "[$Ha $Hb]"). iIntros (v Hv) "[Ha Hb]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). compare_jump. compare_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht". iApply @wp_value.
    iDestruct ("Henter" with "Hw") as (frac) "[Hmsg Hcall]".
    iApply (wp_wand with "(Hcall Hmsg)"). iIntros (u) "Hdepth".
    iDestruct "Hdepth" as (n Hu) "Hdepth".
    iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    destruct (bool_decide (n ≠ 0)).
    - iDestruct "Hnext" as "[Hfail _]". iDestruct "Hdepth" as (e after Hfail) "Hw".
      iDestruct (cf_close_args _ _ _ _ _ _ Hl Hi with "[$Ha $Hb $Hc]") as "(Ha & Hb & Hc)".
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
      compare_jump. iApply wps_return. iFrame. by iApply ("Hfail" with "[] Hw").
    - iDestruct "Hnext" as "[_ Hbody]". iDestruct "Hdepth" as (mid Henter) "[Htoken Hw]".
      compare_jump. by iApply ("Hbody" with "[] Htoken Hw [$Ha $Hb $Hc] Hr Ht").
  Qed.
End Enter.
