From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors ExceptionFields ArgumentSwap.
From SnakeEyes.Iris Require Import Contract ArgumentSwap.
From SnakeEyes.CAPI Require Import Unary Binary Stack TwoArgs PointerLocal
  Reference Binding ExceptionFields.
From SnakeEyes.Examples.ArgumentSwap Require Import Code.

Local Open Scope string_scope.

Definition implementation order :=
  match order with
  | BeforeDrop => impl_client_args_before_drop
  | AfterDrop => impl_client_args_after_drop
  end.

Section Swap.
  Context `{!refinedcG Σ}.

  (* The two runs differ only in which of the two saved local variables
     must remain live over the penultimate call. *)
  Theorem wp_body order client get set (drop : loc) p q (Φ : val -> iProp Σ) :
    fntbl_entry client (implementation order get set drop) -∗
    calls (getter_entry get) (projected_binding (pair_call set) (λ _,tt))
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _,tt))
      (λ v,is_Some (val_to_loc v)) order p q Φ -∗
    WP call_pair client p q {{ Φ }}.
  Proof.
    destruct order; iIntros "Hfn Hcalls".
    all: iApply (wp_pair_frame _ "receiver" "value" with "Hfn"); [done|done|].
    all: iIntros (a b locals Ha Hb) "Ha Hb Hlocals";
      rewrite /indexed_locals /pair_post;
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen;
      destruct locals as [|answer [|held [|z zs]]]; try discriminate.
    all: simpl; iDestruct "Hlocals" as "(Hans & Hheld & _)"; indexed_jump.
    all: iEval (rewrite /calls /finish /=) in "Hcalls";
      iApply (wps_get_local with "Ha Hheld Hcalls"); first done.
    all: iIntros (s) "Ha Hheld Hset";
      wps_bind; iApply wp_call_bind; iApply @wp_value; simpl;
      iApply (wp_ptr_local _ _ _ Ha with "Ha"); iIntros "Ha";
      iApply (wp_ptr_local _ _ _ Hb with "Hb"); iIntros "Hb";
      iApply (wp_wand with "Hset"); iIntros (ignored) "Hrest";
      iApply wps_exprs; iApply step_fupd_intro => //; iModIntro.
    1: iApply (wps_get_local with "Ha Hans Hrest"); [done|iIntros (v) "Ha Hans Hdrop"];
      iApply (wps_use_local with "Hheld Hdrop"); iIntros "Hheld Hpost".
    2: iApply (wps_use_local with "Hheld Hrest"); iIntros "Hheld Hget";
      iApply (wps_get_local with "Ha Hans Hget"); [done|iIntros (v) "Ha Hans Hpost"].
    all: wps_bind; iApply (wp_use_local with "Hans"); iIntros "Hans";
      iApply wps_return;
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha";
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb"; simpl; by iFrame.
  Qed.

  (* A finalizer can reenter the same accessors. The saved tuple
     and the copy are independent strong references. The C frame
     preserves both pointer values until their respective drops. *)
  Lemma wp_replace_body client get retain set drop p q (Q : iProp Σ) :
    fntbl_entry client (impl_client_replace_args get set drop retain) -∗
    WP call_ptr get p {{ held, ⌜is_Some (val_to_loc held)⌝ ∗
      WP call_ptr retain q {{ copy, ⌜is_Some (val_to_loc copy)⌝ ∗
      WP Call (Val set) [Val p;Val copy] {{ _,
      WP Call (Val drop) [Val copy] {{ _, WP Call (Val drop) [Val held] {{ _,Q }} }} }} }} }} -∗
    WP call_pair client p q {{ _,Q }}.
  Proof.
    iIntros "Hfn Hget". iApply (wp_pair_frame _ "receiver" "value" with "Hfn"); [done|done|].
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    rewrite /indexed_locals /pair_post.
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|held [|copy [|z zs]]]; try discriminate.
    simpl. iDestruct "Hlocals" as "(Hheld & Hcopy & _)". indexed_jump.
    iApply (wps_get_local with "Ha Hheld Hget"); first done.
    iIntros (s) "Ha Hheld Hretain".
    iApply (wps_get_local with "Hb Hcopy Hretain"); first done.
    iIntros (v) "Hb Hcopy Hset".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_read_local with "Hcopy"). iIntros "Hcopy".
    iApply (wp_wand with "Hset"). iIntros (ignored) "Hrelease".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply (wps_use_local with "Hcopy Hrelease").
    iIntros "Hcopy Hdrop".
    iApply (wps_use_local with "Hheld Hdrop"). iIntros "Hheld HQ".
    iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". simpl. by iFrame.
  Qed.

  Context {W O E : Type}.
  Variable m : field_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Theorem wp_swap order client get set drop p q x e value w err :
    instance_of (view m) w x = Some e ->
    readable m release order x e value w err ->
    fntbl_entry client (implementation order get set drop) -∗
    getter_spec m runtime receiver owned Args get -∗
    set_args_spec m runtime receiver set -∗
    decref_spec runtime owned release drop -∗
    receiver p x -∗ live_argument receiver q (Some value) -∗ runtime w err -∗
    WP call_pair client p q {{ v,
      receiver p x ∗ live_argument receiver q (Some value) ∗
      ∃ answer t, ⌜swap m release order e value w err answer t⌝ ∗
        optional_ref owned (Some answer) v ∗ runtime t err }}.
  Proof.
    iIntros (Hx Hread) "Hfn Hget Hput Hdrop Hp Hq Hw".
    iApply (wp_body with "Hfn"). iEval (rewrite decref_spec_equiv) in "Hdrop".
    have Hvalid v h : pointer_value v h -> is_Some (val_to_loc v).
    { destruct h as [h|]; first by intros [Hv _]; exists h.
      intros Hv. by exists NULL_loc. }
    by iApply (run_swap m runtime receiver owned (live_argument receiver)
      pointer_value release (λ v,is_Some (val_to_loc v)) Hvalid
      (getter_entry get) (projected_binding (pair_call set) (λ _,tt))
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _,tt))
      order p q x e value w err Hx Hread with "Hget Hput Hdrop Hp Hq Hw").
  Qed.
End Swap.
