From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length ContainerSize.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.ContainerSize.
From SnakeEyes.CAPI Require Import Unary Binding Size.

Section ContainerSize.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable view : container_view World Object (max_int ssize_t).
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  (* Contract for a live, fully initialized receiver of the required family. *)
  Definition container_size_spec kind (f : loc) : iProp Σ :=
    (□ ∀ p o w n, ⌜view kind w o = Some n⌝ -∗ receiver p o -∗ runtime w None -∗
      WP call_ptr f p {{ v, ⌜val_to_Z v ssize_t = Some (length_Z n)⌝ ∗
                           receiver p o ∗ runtime w None }})%I.

  Definition container_binding (f : loc) : binding Σ loc (length_value (max_int ssize_t)) :=
    caesium_binding (call_ptr f) (λ v n, val_to_Z v ssize_t = Some (length_Z n)).

  Lemma container_size_spec_equiv kind f :
    container_size_spec kind f ⊣⊢
    Iris.ContainerSize.container_size_spec view runtime receiver kind (container_binding f).
  Proof.
    iSplit; iIntros "#H !>" (p o w n Hview) "Hp Hw";
      iPoseProof ("H" $! p o w n with "[//] Hp Hw") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (v) "Hpost".
    - iDestruct "Hpost" as "(%Hv & Hp & Hw)". iExists n. by iFrame.
    - iDestruct "Hpost" as (r Hv ->) "[$ $]". done.
  Qed.

  Context {Slot : Type}.
  Variable lookup : World -> Object -> option Slot.
  Variable missing : Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World ->
    api_result (length_value (max_int ssize_t)) Exception -> World -> Prop.
  Let action := length_call (max_int ssize_t) lookup missing invoke.

  Definition payload_post kind p x w v : iProp Σ :=
    (∃ out, ⌜size_encoding v out⌝ ∗
      unary_post runtime receiver (size_then_payload view kind action) p x w out)%I.

  Lemma wp_size_then_payload_calls kind size direct p x w :
    readable_after view kind action x w ->
    size_spec lookup missing invoke runtime receiver size -∗ container_size_spec kind direct -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr size p {{ v, ∃ out, ⌜size_encoding (Exception:=Exception) v out⌝ ∗
      match out with
      | Returned _ => WP call_ptr direct p {{ payload_post kind p x w }}
      | Raised _ => payload_post kind p x w (i2v (-1) ssize_t)
      end }}.
  Proof.
    intros Hview. rewrite size_spec_equiv container_size_spec_equiv.
    iIntros "Hsize Hdirect Hp Hw".
    iPoseProof (Iris.ContainerSize.run_size_then_payload view runtime receiver action kind
      (size_binding size) (container_binding direct) p x w Hview with "Hsize Hdirect Hp Hw")
      as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (out Hv) "H".
    iExists out. iSplit; first done. destruct out as [n|e].
    - iApply (wp_wand with "H"). iIntros (r) "H". iDestruct "H" as (length Hr) "H".
      iExists (Returned length). by iFrame.
    - iExists (Raised e). by iFrame.
  Qed.
End ContainerSize.
