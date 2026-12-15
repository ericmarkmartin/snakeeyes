From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import Contract Memory ObjectInit.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Ternary Ssize Memory.

Definition c_target := Target 16 24 8 (max_int ssize_t).
Definition empty_layout := InstanceLayout 16 0 0 0.
Definition fixed_arg (_ : unit) (n : option Z) := n = None.
Definition variable_arg v (n : option Z) := exists k, index_value v k /\ n = Some k.
Definition input_pointer v p := val_to_loc v = Some p.

Lemma plain_empty : plain_fits c_target empty_layout None.
Proof. repeat split; done. Qed.

Section Binding.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : init_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable fresh : loc -> O -> O -> instance_layout -> option Z -> val -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition init_binding (api : loc) :=
    pointer_result (Σ:=Σ) (λ a : val * loc * unit, Call (Val api) [Val a.1.1; Val a.1.2]).

  Definition init_api api :=
    init_spec c_target m runtime receiver NULL_loc fresh
      (owned_block token) input_pointer fixed_arg (init_binding api).

  Definition init_var_api (api : loc) :=
    init_spec c_target m runtime receiver NULL_loc fresh
      (owned_block token) input_pointer variable_arg
      (pointer_result (λ a : val * loc * val, Call (Val api) [Val a.1.1; Val a.1.2; Val a.2])).

  Definition alloc_api (api : loc) :=
    generic_alloc_spec c_target m runtime receiver NULL_loc fresh zero_byte index_value
      (pointer_result (λ a : loc * val, call_index api a.1 a.2)).

  Definition new_api (api : loc) :=
    generic_new_spec c_target m runtime receiver NULL_loc fresh zero_byte owned
      (pointer_result (λ a : loc * loc * loc, call_three api a.1.1 (val_of_loc a.1.2) a.2)).

  Definition empty_result h cls w (v : val) : iProp Σ :=
    (∃ q, ⌜val_to_loc v = Some q⌝ ∗ receiver h cls ∗
      ((∃ e after, ⌜q = NULL_loc ∧ no_memory m w e after⌝ ∗ runtime after (Some e)) ∨
       ∃ x after, ⌜q ≠ NULL_loc ∧ installed m cls None w x after⌝ ∗
         fresh q x cls empty_layout None [] ∗ runtime after None))%I.

  (* The requested block has exactly the header size. The postcondition
     exposes no bytes of the old uninitialized allocation. *)
  Lemma wp_init_malloc api h cls w v p :
    input_pointer v p ->
    layout_at m w cls empty_layout -> raw_ok m w cls ->
    init_api api -∗ receiver h cls -∗ runtime w None -∗
    SnakeEyes.Iris.Memory.alloc_post NULL_loc zero_byte (max_int ssize_t) (owned_block token)
      ObjectDomain (Uninitialized 16) p -∗
    WP Call (Val api) [Val v; Val h] {{ empty_result h cls w }}.
  Proof.
    iIntros (Hv Hl Hraw) "Hinit Hh Hw Hblock".
    iPoseProof (after_malloc c_target m runtime receiver NULL_loc fresh zero_byte
      (owned_block token) input_pointer fixed_arg (init_binding api)
      v h tt p cls w empty_layout None Hv eq_refl (conj Hl (conj Hraw plain_empty))
      with "Hinit Hh Hw Hblock") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "H".
    iDestruct "H" as (q Hq) "[Hh [Hfail|Hok]]".
    - iExists q. iFrame "Hh". iSplit; first done. by iLeft.
    - iDestruct "Hok" as (x data after [Hnz [Hstep Hlen]]) "[Hfresh Hw]".
      have Hbytes : payload c_target None data = [].
      { unfold payload. change (Z.of_nat (length data) = 16) in Hlen.
        change (skipn 16 data = []). apply skipn_all2. lia. }
      iEval (rewrite Hbytes) in "Hfresh".
      iExists q. iFrame "Hh". iSplit; first done. iRight. iExists x, after. by iFrame.
  Qed.
End Binding.
