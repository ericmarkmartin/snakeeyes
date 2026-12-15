From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Methods VectorArguments VectorCall.
From SnakeEyes.CPython Require Import MethodDispatch RichSlotStack RichSlotCall VectorUnboundFrame
  VectorDispatchFrame VectorBridge VectorFields VectorClients CheckCallFrame Thread
  RichSlotCode RichSlotFrame RichSlot.
From SnakeEyes.CAPI Require Import Reference VectorCount VectorArray VectorCall.

Section Comparison.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.

  Local Notation params := (arguments receiver address FunctionEntry).
  Local Notation target_root := (λ fn target, receiver fn (method_function target)).

  Definition vector_locations : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      ⌜p = address x ∧ p.2 ≠ 0 ∧ live (heap_of m w) x⌝)%I.

  Definition comparison_frame stack raw p (unbound : bool) :=
    VectorFrame (VectorUnboundFrame.method_vector stack unbound) raw NULL_loc (1/2)
      (if unbound then None else Some p).

  Definition comparison_args (x y : Id) (unbound : bool) :=
    VectorArgs (if unbound then [x; y] else [y]) [].

  Lemma comparison_frame_loan stack raw x y unbound :
    val_to_Z raw u64 = Some (method_count 2 unbound) ->
    (address x).2 ≠ 0 -> (address y).2 ≠ 0 ->
    let fr := comparison_frame stack raw (address x) unbound in
    let args := comparison_args x y unbound in
    let P := (comparison_cells stack (address x) (address y) unbound ∗
               receiver (address x) x ∗ receiver (address y) y)%I in
    P -∗ params fr None args ∗ (params fr None args -∗ P).
  Proof.
    iIntros (Hraw Hx Hy fr args P) "(Hcells & Hx & Hy)".
    have Hframe : framed_count fr (Z.of_nat (positional_count args)) ∧ (read_share fr ≤ 1)%Qp.
    { destruct unbound; by repeat split. }
    rewrite /arguments. destruct unbound.
    - iSplitL; first by simpl; iFrame.
      simpl. iIntros "(_ & _ & ((_ & Hx) & (_ & Hy) & _) & Hcells)". by iFrame.
    - iSplitL "Hcells Hy"; first by simpl; iFrame.
      simpl. iIntros "(_ & _ & ((_ & Hy) & _) & Hcells)". by iFrame.
  Qed.

  Lemma comparison_invocation x y target w out after :
    recorded_target x target ->
    direct m (method_function target) (comparison_args x y (method_unbound target)) w out after ->
    invoke_target (methods m) [y] target w out after.
  Proof.
    intros Hrecord [Hrun _].
    rewrite /invoke_target /method_arguments Hrecord.
    by destruct (method_unbound target).
  Qed.

  (* The lookup target is an owned callable. Lend its root in the
     receiver role for dispatch and recover the same root for decref. *)
  Theorem wp_comparison_vectorcall vector t :
    vector_locations -∗ vector_tstate_spec m runtime receiver owned address t vector -∗
    rs_vector_spec (methods m) runtime receiver owned target_root vector t.
  Proof.
    iIntros "#Hloc #Hcall !>" (fn target stack p q x y w raw Hrecord Hraw)
      "Hcells Hp Hq Hfn Hw".
    iDestruct ("Hloc" with "Hp Hw") as %(-> & Hx & Hlive).
    iDestruct ("Hloc" with "Hq Hw") as %(-> & Hy & Hother).
    set unbound := method_unbound target.
    set fr := comparison_frame stack raw (address x) unbound.
    set args := comparison_args x y unbound.
    have Hready : ready m FunctionEntry w (method_function target) None args.
    { split; last done. apply valid_without_names. split; first done.
      by destruct unbound; repeat constructor. }
    iDestruct (comparison_frame_loan _ _ x y _ Hraw Hx Hy with "[$Hcells $Hp $Hq]")
      as "[Hargs Hclose]".
    iPoseProof ("Hcall" $! fn fr (method_function target) None args w
      with "[] Hfn Hargs Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (r) "(Hfn & Hargs & Hpost)".
    iDestruct ("Hclose" with "Hargs") as "(Hcells & Hp & Hq)".
    iFrame "Hcells Hp Hq Hfn". iDestruct "Hpost" as (out after Hrun) "Hnew".
    iExists out, after. iFrame. iPureIntro. by apply (comparison_invocation x _ _ _ _ _ Hrecord).
  Qed.
End Comparison.

Section Link.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable t tls : loc.
  Variable resolve : W -> Id -> option addr.
  Variable checker : check_symbols.
  Variable class : W -> E -> loc.
  Variable slot : rich_slot_symbols.
  Local Notation target_root := (λ fn target, receiver fn (method_function target)).

  Theorem wp_comparison_vector_dispatch :
    rs_get slot = vc_get env ->
    vector_implementation m runtime receiver owned address env t tls resolve checker class -∗
    vector_locations m runtime receiver address -∗
    fntbl_entry (rs_unbound slot) (impl_vectorcall_unbound (vc_dispatch env)) -∗
    drop_target_spec (methods m) runtime target_root (rs_drop slot) -∗
    thread_get runtime (rs_get slot) t ∗
      rs_call_support (methods m) runtime receiver owned target_root slot (vc_dispatch env) t.
  Proof.
    iIntros (Hget) "Himpl Hloc Hunbound Hdrop".
    iDestruct (wp_vector_implementation with "Himpl") as "[Hget Hcall]".
    rewrite Hget. iFrame. by iApply (wp_comparison_vectorcall with "Hloc Hcall").
  Qed.
End Link.
