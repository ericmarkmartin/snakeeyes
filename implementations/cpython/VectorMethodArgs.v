From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Methods VectorArguments VectorCall.
From SnakeEyes.CPython Require Import VectorUnboundFrame.
From SnakeEyes.CAPI Require Import PointerArray Reference VectorCount VectorArray VectorRead VectorCall.

Local Open Scope Z_scope.

Definition vm_input {Id} x (a : vector_args Id) :=
  VectorArgs (x :: vector_positional a) (vector_keywords a).

Definition vm_arguments {Id} x (a : vector_args Id) (unbound : bool) :=
  if unbound then vm_input x a else a.

Definition vm_raw {Id} (fr : vector_frame) (a : vector_args Id) :=
  encode_count (Z.of_nat (positional_count a)) (bool_decide (is_Some (saved_pointer fr))).

Definition vm_adjust (unbound : bool) raw := if unbound then nargs raw else raw - 1.

Definition vm_forward fr (unbound : bool) v :=
  VectorFrame (VectorUnboundFrame.method_vector (values_pointer fr) unbound) v
    (names_pointer fr) (read_share fr) (if unbound then None else saved_pointer fr).

Lemma vm_encoding {Id} fr (x : Id) a unbound v :
  framed_count fr (Z.of_nat (positional_count (vm_input x a))) ->
  val_to_Z v u64 = Some (vm_adjust unbound (vm_raw fr (vm_input x a))) ->
  framed_count (vm_forward fr unbound v) (Z.of_nat (positional_count (vm_arguments x a unbound))).
Proof.
  rewrite /framed_count /vm_arguments /vm_forward /vm_raw /vm_adjust.
  have Hn : Z.of_nat (positional_count (vm_input x a)) = 1 + Z.of_nat (positional_count a).
  { rewrite /vm_input /positional_count /=. lia. }
  rewrite Hn. intros [Hlt _] Hv. destruct unbound.
  - rewrite Hn. split; first done. rewrite (proj1 (count_inverse
      (1 + Z.of_nat (positional_count a)) _ ltac:(lia))) in Hv. exact Hv.
  - split; first lia. simpl. rewrite Hv. f_equal.
    destruct (bool_decide (is_Some (saved_pointer fr))); simpl; lia.
Qed.

Section Loan.
  Context {Id : Type} `{!refinedcG Σ}.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Local Notation inputs := (arguments receiver address).
  Local Notation argument := (λ x, live_argument receiver (address x) (Some x)).

  Lemma vm_receiver fr names x a :
    inputs MethodEntry fr names (vm_input x a) -∗
    argument x ∗ pointer_array (values_pointer fr) (read_share fr) [address x] ∗
      (argument x -∗ pointer_array (values_pointer fr) (read_share fr) [address x] -∗
        inputs MethodEntry fr names (vm_input x a)).
  Proof.
    iIntros "(%Hcount & Hnames & Hargs & Hcells)".
    iDestruct (read_method_array _ _ _ _ (proj2 Hcount) with "Hcells") as "[Harray Hclose]".
    iEval (rewrite /vector_values /vm_input /=) in "Hargs Harray".
    iDestruct "Hargs" as "[$ Hargs]". iDestruct "Harray" as "(%Ha & Hx & Htail)".
    iSplitL "Hx"; first by simpl; iFrame.
    iIntros "Hx (_ & Hcell & _)". rewrite /arguments /vector_values /vm_input /=.
    iFrame. iSplit; first done. iApply "Hclose". simpl. by iFrame.
  Qed.

  Lemma vm_after_receiver fr names x a :
    inputs MethodEntry fr names (vm_input x a) -∗
    loc_in_bounds (values_pointer fr offset{void*}ₗ 1) 0.
  Proof.
    iIntros "Hargs". iDestruct (vm_receiver with "Hargs") as "(_ & Hx & _)".
    iDestruct (pointer_array_bounds _ _ [address x] ltac:(done) with "Hx") as "#Hbounds".
    iApply (loc_in_bounds_offset with "Hbounds"); first done.
    all: destruct fr as [[id p] ? ? ? ?]; simpl; lia.
  Qed.

  Lemma vm_skip_cells p q saved x xs :
    cells MethodEntry p q saved (x :: xs) -∗
    cells FunctionEntry (p offset{void*}ₗ 1) q saved xs ∗
    (cells FunctionEntry (p offset{void*}ₗ 1) q saved xs -∗
      cells MethodEntry p q saved (x :: xs)).
  Proof.
    destruct saved as [old|].
    - iIntros "[-> H]". rewrite /cells /before offset_loc_offset_loc offset_loc_0.
      iFrame. by iIntros "$".
    - rewrite (method_skips_receiver false). iIntros "[Hhead $]". by iIntros "$"; iFrame.
  Qed.

  (* An unbound descriptor receives the original values, with any
     writable receiver downgraded to the array read share. A bound
     callable skips it and may use it as scratch only when authorized. *)
  Lemma vm_forward_loan fr names x a unbound v :
    val_to_Z v u64 = Some (vm_adjust unbound (vm_raw fr (vm_input x a))) ->
    let next := inputs FunctionEntry (vm_forward fr unbound v) names (vm_arguments x a unbound) in
    inputs MethodEntry fr names (vm_input x a) -∗
    next ∗ (next -∗ inputs MethodEntry fr names (vm_input x a)).
  Proof.
    iIntros (Hv next) "(%Hcount & Hnames & Hrefs & Hcells)".
    have Hnext := vm_encoding fr x a unbound v (proj1 Hcount) Hv.
    rewrite /next /arguments.
    destruct unbound.
    - iDestruct (read_method_array _ _ _ _ (proj2 Hcount) with "Hcells") as "[Hcells Hrestore]".
      iSplitR "Hrestore".
      + iSplit; first by iPureIntro; split; [done|apply Hcount]. by iFrame.
      + iIntros "(_ & $ & $ & Hcells)". iSplit; first done. by iApply "Hrestore".
    - iEval (rewrite /vector_values /vm_input /=) in "Hrefs Hcells".
      iDestruct "Hrefs" as "[Hx Hrefs]".
      iDestruct (vm_skip_cells with "Hcells") as "[Hcells Hrestore]".
      iSplitR "Hrestore Hx".
      + iSplit; first by iPureIntro; split; [done|apply Hcount]. by iFrame.
      + iIntros "(_ & Hnames & Hrefs & Hcells)".
        rewrite /vector_values /vm_input /=. iFrame. iSplit; first done.
        by iApply "Hrestore".
  Qed.
End Loan.
