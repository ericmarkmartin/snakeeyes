From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Errors ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership Contract.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import Unary Binary Reference Status Binding HandleTable
  ExceptionFields.
Require SnakeEyes.CAPI.ExceptionSlot.

Definition pointer {Id} (tab : table Id) (value : option Id) :=
  default NULL_loc (address tab <$> value).

Section Borrowed.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable tab : table Id.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation own := (ExceptionSlot.owned γ tab physical_ref).

  Definition argument value :=
    match value with Some x => own (address tab x) x | None => emp%I end.

  Lemma borrowed q value :
    live_argument own q value ⊣⊢ ⌜q = pointer tab value⌝ ∗ argument value.
  Proof.
    destruct value as [x|]; last by rewrite right_id.
    iSplit.
    - iIntros "[_ [%Hp Hr]]". subst q. by iFrame.
    - iIntros "[-> Hr]". iFrame. iPureIntro. apply nonnull.
  Qed.
End Borrowed.

Section Trace.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable physical : W -> gmultiset Id -> option Id -> iProp Σ.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab src).
  Local Notation recv := (ExceptionSlot.receiver γ site tab physical_ref).
  Local Notation own := (ExceptionSlot.owned γ tab physical_ref).
  Local Notation arg := (argument γ tab physical_ref).
  Local Notation state := (ExceptionSlot.state γ η site m Trace physical).
  Local Notation visible := (ExceptionSlot.visible γ η site m Trace physical).
  Local Notation instance w x := (instance_of (view m) w x).

  (* The ordinary ledger already includes the receiver and every
     non-null input. Neither occurrence is consumed. The indicator
     can gain one independent root on a rejected assignment. *)
  Definition writing api w rs value :=
    (own ptr src -∗ arg value -∗ state w rs None -∗
      WP call_pair api ptr (pointer tab value) {{ v,own ptr src ∗ arg value ∗
        ∃ out t,⌜set_trace m src w value out t⌝ ∗
          int_result (λ t err,state t rs err) status_code out t v }})%I.

  Definition setter api :=
    (□ ∀ w rs value,⌜instance w src = Some src⌝ -∗ writing api w rs value)%I.

  Theorem focused_api api :
    Iris.ExceptionSlot.identifies site m -> setter api -∗
      Iris.ExceptionFields.set_trace_spec m visible recv (live_argument own)
        (int_binding status_code (pair_call api)).
  Proof.
    intros Hid. iIntros "#Hapi !>" (p q x e value w Hx) "[-> [%Hp Hr]] Hq Hw".
    specialize (Hid w e Hx). subst e p.
    iDestruct (borrowed with "Hq") as "[-> Hq]". iDestruct "Hw" as (rs) "Hw".
    iPoseProof ("Hapi" $! w rs value with "[//] [Hr] Hq Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "(Hr & Hq & H)".
    iDestruct "H" as (out t Hstep) "H". iEval (rewrite int_result_equiv) in "H".
    iDestruct "H" as "[Hv Hw]". iExists out. iFrame "Hv". iExists t.
    iSplit; first done. iSplitR "Hw"; last by iExists rs.
    iSplitL "Hr"; first by iFrame. rewrite borrowed. by iFrame.
  Qed.

  (* The legacy C interface uses the same permission for receiver
     and argument. It can use [own] directly in a view that recognizes
     just this receiver. A broader view can use [focused_api]. *)
  Theorem setter_api api :
    (∀ w x e,instance w x = Some e -> x = src ∧ e = src) ->
    setter api -∗ set_trace_spec m visible own api.
  Proof.
    intros Honly. have Hid : Iris.ExceptionSlot.identifies site m.
    { intros w e Hx. exact (proj2 (Honly _ _ _ Hx)). }
    rewrite set_trace_spec_equiv. iIntros "Hapi".
    iPoseProof (focused_api _ Hid with "Hapi") as "#H".
    iIntros "!>" (p q x e value w Hx) "Hp Hq Hw".
    iPoseProof ("H" $! p q x e value w with "[//] [Hp] Hq Hw") as "Hcall".
    { iFrame. iPureIntro. by apply (proj1 (Honly _ _ _ Hx)). }
    iApply (run_wand with "Hcall"). iIntros (out) "Hout".
    iDestruct "Hout" as (t Hstep) "[[[_ Hp] Hq] Hw]". iExists t. by iFrame.
  Qed.
End Trace.
