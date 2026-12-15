From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DescriptorDefs MemberType Members.
From SnakeEyes.Iris Require Import Contract Effects Members.
From SnakeEyes.CAPI Require Import Binary Ternary Binding Reference Status ObjectCall
  MethodDef DescriptorDefs CString.

Definition get_call api (arg : loc * loc) := call_pair api arg.1 arg.2.
Definition set_call api (arg : loc * loc * loc) := call_three api arg.1.1 (val_of_loc arg.1.2) arg.2.

Section Members.
  Context `{!refinedcG Σ} {W B O D E : Type}.
  Variable m : member_model W B O D E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable storage : W -> loc -> B -> member_def -> iProp Σ.
  Variable N : namespace.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition get_api api :=
    get_spec m runtime storage (member_entry N) (object_binding owned (get_call api)).

  Definition set_api api :=
    set_spec m runtime storage (member_entry N) (live_argument receiver)
      (int_binding status_code (set_call api)).

  Definition pair_result :=
    set_get_post m runtime storage (live_argument receiver) pointer_value owned.

  Lemma wp_set_get_calls put read p q h base d x w :
    set_api put -∗ get_api read -∗ slot m storage w p base d -∗ member_entry N q d -∗
    live_argument receiver h x -∗ runtime w None -∗
    WP set_call put (p,q,h) {{ v, ∃ out : api_result unit E,
      ⌜val_to_Z v i32 = Some (encode_result status_code (-1) out).1⌝ ∗
      match out with
      | Returned _ => WP get_call read (p,q) {{ pair_result p h base d x w }}
      | Raised _ => pair_result p h base d x w (val_of_loc NULL_loc)
      end }}.
  Proof.
    iIntros "Hput Hread Hs #Hd Hx Hw".
    iPoseProof (run_set_get m runtime storage (member_entry N) (live_argument receiver)
      pointer_value owned (int_binding status_code (set_call put)) (projected_binding (get_call read) id)
      p q h base d x w with "Hput Hread Hs Hd Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "H". iExists out. iSplit; first done.
    destruct out; first done. iApply "H". iPureIntro. apply val_to_of_loc.
  Qed.

  (* An isolated long at offset zero is useful to observe the physical
     contents even when the setter reports an error. The general API
     also allows a storage invariant shared with callbacks. *)
  Variable address : B -> loc.

  Definition long_slot w (p : loc) base d :=
    (∃ n, ⌜p = address base ∧ p.2 ≠ 0 ∧ member_type d = 2 ∧ member_offset d = 0 ∧
       view m w base d = Some (Number n)⌝ ∗ integer p 1 i64 n)%I.

  Definition read_back_post p h base d x w v :=
    (∃ out after n, ⌜set m base d (Some x) w out after ∧
       val_to_Z v i64 = Some n ∧ view m after base d = Some (Number n) ∧
       match out with
       | Returned _ => ∃ mid, to_long m x w (Returned n) mid
       | Raised _ => n = -1
       end⌝ ∗ slot m long_slot after p base d ∗ live_argument receiver h (Some x) ∗
       runtime after (pending out))%I.

  Lemma wp_store_long put p q h base d x w :
    relative d = false -> read_only d = false ->
    set_spec m runtime long_slot (member_entry N) (live_argument receiver)
      (int_binding status_code (set_call put)) -∗ slot m long_slot w p base d -∗ member_entry N q d -∗
    live_argument receiver h (Some x) -∗ runtime w None -∗
    WP set_call put (p,q,h) {{ _, ∃ v n, ⌜has_layout_loc p (it_layout i64) ∧ val_to_Z v i64 = Some n⌝ ∗
      p ↦ v ∗ (p ↦ v -∗ read_back_post p h base d x w v) }}.
  Proof.
    iIntros (Hrel Hro) "#Hset Hs #Hd Hx Hw".
    iPoseProof ("Hset" $! p q h base d (Some x) w with "Hs Hd Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (status) "H".
    iDestruct "H" as (out _) "H".
    iDestruct "H" as (after Hset) "[[[%Hr Hslot] Hx] Hw]".
    iDestruct "Hslot" as (n Hok) "Hcell".
    iDestruct "Hcell" as (v Hv) "Hp". iExists v,n. iFrame "Hp". iSplit; first done.
    iIntros "Hp". iExists out,after,n. iFrame "Hx Hw".
    iSplit.
    - iPureIntro. destruct Hok as (_ & _ & Ht & _ & Hview).
      have Hkind : MemberType.layout d = SignedWord false by rewrite /MemberType.layout Ht.
      split; first done. split; first exact (proj2 Hv). split; first done.
      destruct out as [[]|e].
      + destruct (long_success _ _ _ _ _ _ Hrel Hro Hkind Hset) as (k & mid & Hconv & Hk).
        rewrite Hview in Hk. injection Hk as <-. by exists mid.
      + destruct (long_error _ _ _ _ _ _ _ Hrel Hro Hkind Hset) as [Hk _]. congruence.
    - iSplit; first done. iExists n. iSplit; first done. iExists v. by iFrame.
  Qed.
End Members.
