From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Length.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing ResolveLabels.

(* A concrete action may resolve choices left open by its specification.
   Progress is required on the specification's domain. Outside it we
   make no assumptions about the implementation. *)
Definition implements_action {W Id A} (spec impl : runtime_action W Id A) :=
  ∀ x w, enabled spec x w ->
    enabled impl x w ∧ (∀ out after, impl x w out after -> spec x w out after).

Section Refinement.
  Context {W Id A : Type}.
  Implicit Types (spec impl middle : runtime_action W Id A).

  Lemma implements_refl spec : implements_action spec spec.
  Proof. intros x w H. by split. Qed.

  Lemma implements_trans spec middle impl :
    implements_action spec middle -> implements_action middle impl ->
    implements_action spec impl.
  Proof.
    intros H1 H2 x w Hready. destruct (H1 x w Hready) as [Hmid Hin].
    destruct (H2 x w Hmid) as [Himpl Hout]. split; first done. eauto.
  Qed.

  Context `{!ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.

  Lemma binding_refines spec impl x Φ :
    implements_action spec impl ->
    run (transition_binding δ spec) x Φ -∗ run (transition_binding δ impl) x Φ.
  Proof.
    iIntros (Himpl) "Hrun". iDestruct "Hrun" as (w) "(Ht & %Hready & Hstep)".
    destruct (Himpl x w Hready) as [Hactive Hin].
    iExists w. iFrame "Ht". iSplit; first done.
    iIntros (r after Hact) "Ht". iApply ("Hstep" with "[] Ht"). iPureIntro. by apply Hin.
  Qed.

  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.

  Lemma operation_refines spec impl Γ x K :
    implements_action spec impl ->
    operation_typed γ δ heap extra spec Γ x K ->
    operation_typed γ δ heap extra impl Γ x K.
  Proof.
    iIntros (Himpl Htyped w) "Hx Hw Henv".
    iApply (binding_refines _ _ _ _ Himpl). by iApply (Htyped w with "Hx Hw Henv").
  Qed.
End Refinement.

Section Resolution.
  Context {W Id Slot F G : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable select : G -> F.
  Variable impl : G -> runtime_action W Id unit.

  Definition callback_layer := runtime_layer m impl (invoke_length m).

  Definition realizes_labels :=
    ∀ g, implements_action (invoke_callback m (select g)) (impl g).

  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.

  (* A concrete program can use an entirely different set of labels.
     The only obligation is to justify the selected specification at
     each concrete entry. The program and its postcondition are fixed. *)
  Theorem typed_entries methods Γ zs body Q :
    realizes_labels ->
    implements_action (size_action m) (size_action (runtime_layer m impl methods)) ->
    typed_regs m γ δ heap extra Γ zs (resolve_code select body) Q ->
    typed_regs (runtime_layer m impl methods) γ δ heap extra Γ zs body Q.
  Proof.
    intros Himpl Hsize Htyped. remember (resolve_code select body) as summary eqn:Hbody.
    revert body Hbody. induction Htyped as
      [Γ zs i x next Q Hi _ IH|Γ Δ zs f i x next Q Hi Hnames Hcall _ IH|
       Γ zs i x Q Hi Hlength|Γ zs z Q Hpost|
       Γ D P zs i x next Q Hi Hbind Hnames _ IH|
       Γ zs i z yes no Q Hi _ IHyes _ IHno|Γ zs i z Q Hi Hpost|
       Γ D P zs i n x next Q Hi Hitem Hnames _ IH|
       Γ Δ D N P zs f i x yes no Q Hi Hnames Hsep Htry Hfailure _ IHyes _ IHno|
       Γ zs i e Q Hi Hsep Hvalid Hpost|
       Γ L R A B zs summary Q HL HR Hcases _ IHleft _ IHright]; intros source Hsame.
    11:{ eapply TyCases with (L := L) (R := R) (A := A) (B := B); [done|done|done| |].
         - intros HA. by apply (IHleft HA).
         - intros HB. by apply (IHright HB). }
    all: destruct source; simpl in Hsame; try discriminate; inversion Hsame; subst.
    - eapply TyCopy with (x := x); [done|by apply IH].
    - eapply TyCall with (x := x) (Δ := Δ); [done|done| |by apply IH].
      eapply operation_refines; [apply Himpl|exact Hcall].
    - eapply TyLength with (x := x); first done.
      eapply operation_refines; [exact Hsize|exact Hlength].
    - by apply TyConstant.
    - eapply TyBindLength with (x := x) (D := D) (P := P); [done| |done|].
      + eapply operation_refines; [exact Hsize|exact Hbind].
      + intros z Hz. by apply (IH z Hz).
    - eapply TyIfZero with (z := z); [done| |].
      + intros Hz. by apply (IHyes Hz).
      + intros Hz. by apply (IHno Hz).
    - by eapply TyReturnScalar.
    - eapply TyBindItem with (x := x) (D := D) (P := P); [done|done|done|].
      intros y Hy. by apply (IH y Hy).
    - eapply TyTryCall with (x := x) (Δ := Δ) (D := D) (N := N) (P := P);
        [done|done|done| |done| |].
      + eapply operation_refines; [apply Himpl|exact Htry].
      + intros HN. by apply (IHyes HN).
      + intros e He. by apply (IHno e He).
    - eapply TyRaiseLocal with (e := e); done.
  Qed.

  Theorem typed_resolved Γ zs body Q :
    realizes_labels ->
    typed_regs m γ δ heap extra Γ zs (resolve_code select body) Q ->
    typed_regs callback_layer γ δ heap extra Γ zs body Q.
  Proof.
    intros Himpl Htyped. apply typed_entries; [done|apply implements_refl|done].
  Qed.
End Resolution.

Section Callbacks.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable implementation : F -> runtime_action W Id unit.

  Definition with_callbacks := callback_layer m implementation.

  Definition implements_callbacks :=
    ∀ f, implements_action (invoke_callback m f) (implementation f).

  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.

  (* Instantiating a callback leaves every receiver permission and
     every postcondition from the original derivation intact. *)
  Theorem typed_implementation Γ zs body Q :
    implements_callbacks ->
    typed_regs m γ δ heap extra Γ zs body Q ->
    typed_regs with_callbacks γ δ heap extra Γ zs body Q.
  Proof.
    intros Himpl Htyped. apply (typed_resolved m id implementation); first exact Himpl.
    by rewrite resolve_identity.
  Qed.
End Callbacks.
