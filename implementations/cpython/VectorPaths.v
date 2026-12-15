From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.CAPI Require Import Stack Reference VectorCount.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers CheckCallFrame CheckCall
  VectorFields VectorDispatchFrame.

Local Open Scope string_scope.

Section Paths.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable env : vector_symbols.

  (* Vectorcall callees use nargsf. The tp_call adapter receives the
     masked Py_ssize_t count and is responsible for its own checks. *)
  Definition vd_path t p args v raw names (target : option addr) (Φ : val -> iProp Σ) : iProp Σ :=
    match target with
    | Some fn =>
        WP vector_public (fn_loc fn) p args v names {{ r,
          ∃ out after, new_ref_result runtime owned out after r ∗
            (new_ref_result runtime owned out after r -∗ Φ r) }}
    | None =>
        ∀ n, ⌜val_to_Z n i64 = Some (nargs raw)⌝ -∗
          WP vector_invoke (vc_fallback env) t p args n names {{ Φ }}
    end%I.

  Lemma wps_vd_fallback f t p args v raw names Φ :
    vd_layout f -> val_to_Z v u64 = Some raw ->
    nargs_api (vc_count env) -∗ vd_path t p args v raw names None Φ -∗
    vd_thread f ↦ val_of_loc t -∗ va_args (vd_args f) p args v names -∗ vd_locals f -∗
    WPs Goto "#2" {{ vd_blocks env f, vd_post f Φ }}.
  Proof.
    iIntros ((Ht & Hl & _ & _ & _) Hv) "#Hcount Hpath Ht Hargs (Hr & Hn & Hf)".
    have [Hp [Ha [Hc Hk]]] := Hl.
    iDestruct "Hargs" as "(Hp & Ha & Hc & Hk)".
    vd_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iPoseProof ("Hcount" $! v raw with "[]") as "Hmask"; first done.
    iApply (wp_wand with "Hmask"). iIntros (n Hn).
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hn).
    iIntros (Hsize) "Hn". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hsize Hn with "Hn"). iIntros "Hn".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_int _ _ _ _ Hsize Hn with "Hn") as "Hn".
    iPoseProof (va_forget _ p args _ _ names Hl Hv with "[$Hp $Ha $Hc $Hk]") as "Hargs".
    iApply (wp_wand with "(Hpath [])"); first done. iIntros (r) "Hpost".
    iApply wps_return. by iFrame.
  Qed.

  Lemma result_is_pointer out after v :
    new_ref_result runtime owned out after v -∗ ⌜is_Some (val_to_loc v)⌝.
  Proof.
    destruct out.
    - iIntros "[Href _]". iDestruct "Href" as (p [Hv _]) "_". by iPureIntro; exists p.
    - iIntros "[%Hv _]". by iPureIntro; exists NULL_loc.
  Qed.

  Lemma wps_vd_direct f t p args v raw names fn Φ :
    vd_layout f -> val_to_Z v u64 = Some raw ->
    check_spec runtime owned t (vc_check env) -∗ vd_path t p args v raw names (Some fn) Φ -∗
    vd_thread f ↦ val_of_loc t -∗ va_args (vd_args f) p args v names -∗
    vd_res f ↦|void*| -∗ vd_size f ↦|it_layout i64| -∗ vd_target f ↦ val_of_loc (fn_loc fn) -∗
    WPs Goto "#3" {{ vd_blocks env f, vd_post f Φ }}.
  Proof.
    iIntros ((Ht & Hl & _ & _ & Hf) Hv) "#Hcheck Hpath Ht Hargs Hr Hn Hf".
    have [Hp [Ha [Hc Hk]]] := Hl.
    iDestruct "Hargs" as "(Hp & Ha & Hc & Hk)".
    vd_jump. vd_jump. wps_bind. iApply wp_call_bind.
    iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf".
    iPoseProof (forget_pointer _ _ Hf with "Hf") as "Hf".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wp_wand with "Hpath"). iIntros (r) "Hpost".
    iDestruct "Hpost" as (out after) "[Hnew Hnext]".
    iDestruct (result_is_pointer with "Hnew") as %[z Hz].
    iApply (wps_store _ _ _ PtrOp with "Hr"); first exact (val_to_loc_length r (ex_intro _ _ Hz)).
    iIntros (Hr) "Hr". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_reference_load _ _ _ _ Hr Hz with "Hr"). iIntros "Hr". iApply @wp_value.
    iPoseProof (forget_reference _ _ _ Hr Hz with "Hr") as "Hr".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (va_forget _ p args _ _ names Hl Hv with "[$Hp $Ha $Hc $Hk]") as "Hargs".
    iApply (wp_wand with "(Hcheck Hnew)"). iIntros (result) "[-> Hnew]".
    iApply wps_return. iFrame. by iApply "Hnext".
  Qed.
End Paths.
