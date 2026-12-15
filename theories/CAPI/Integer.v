From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Integer.
Require SnakeEyes.Iris.Integer.
From SnakeEyes.CAPI Require Import Unary Exception Binding Indicator Scalar.

Section Integer.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable payload : World -> Object -> option Z.
  (* Constructing the indicated error can affect the runtime world. *)
  Variable raise_error : conversion_error -> World -> Exception -> World -> Prop.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Definition as_ssize_post p o w v : iProp Σ :=
    (receiver p o ∗
     match as_ssize (max_int ssize_t) (payload w o) with
     | Returned n => ⌜val_to_Z v ssize_t = Some (ssize_value n)⌝ ∗ runtime w None
     | Raised why => ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
         ∃ e after, ⌜raise_error why w e after⌝ ∗ runtime after (Some e)
     end)%I.

  Definition as_ssize_spec (f : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
       WP call_ptr f p {{ as_ssize_post p o w }})%I.

  Definition ssize_entry api :=
    scalar_binding (Σ:=Σ) (E:=Exception) ssize_t (@ssize_value (max_int ssize_t)) (-1)
      (call_ptr api).

  Theorem as_ssize_spec_equiv api :
    as_ssize_spec api ⊣⊢ Iris.Integer.as_ssize_spec (max_int ssize_t) payload raise_error
      runtime receiver (ssize_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p x w) "Hp Hw";
      iApply (wp_wand with "(Hapi Hp Hw)"); iIntros (v) "H".
    - iDestruct "H" as "[Hp H]".
      destruct (as_ssize (max_int ssize_t) (payload w x)) as [n|why] eqn:Hcast.
      + iDestruct "H" as "[Hz Hw]". iExists (Returned n). iFrame "Hz".
        iExists w. iFrame "Hp Hw". by rewrite /Iris.Integer.convert Hcast.
      + iDestruct "H" as "[Hz H]". iDestruct "H" as (e after Hwhy) "Hw".
        iExists (Raised e). iFrame "Hz". iExists after. iFrame "Hp Hw".
        iPureIntro. rewrite /Iris.Integer.convert Hcast. by exists e.
    - iDestruct "H" as (out Hz after Hstep) "[Hp Hw]".
      rewrite /as_ssize_post. iFrame "Hp". unfold Iris.Integer.convert in Hstep.
      destruct (as_ssize (max_int ssize_t) (payload w x)) as [n|why].
      + destruct Hstep as [-> ->]. by iFrame.
      + destruct Hstep as [e [-> Hwhy]]. iSplit; first done. iExists e, after. by iFrame.
  Qed.

  Lemma wp_as_ssize_known api p x w n :
    payload w x = Some n -> -(max_int ssize_t + 1) <= n <= max_int ssize_t ->
    as_ssize_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v ssize_t = Some n⌝ ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hpayload Hrange) "Hapi Hp Hw". iEval (rewrite as_ssize_spec_equiv) in "Hapi".
    iPoseProof (Iris.Integer.run_known (max_int ssize_t) payload raise_error runtime receiver
      (ssize_entry api) p x w n Hpayload Hrange with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hz) "(%Hr & $ & $)". destruct Hr as [r [-> <-]]. done.
  Qed.

  Lemma wp_conversion_probe_call (exception_type : World -> Exception -> loc)
      convert probe p x w :
    as_ssize_spec convert -∗ occurred_spec runtime exception_type probe -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr convert p {{ _, WP Call (Val probe) [] {{
      Iris.Integer.probe_post (max_int ssize_t) payload raise_error runtime receiver
        exception_type pointer_value p x w }} }}.
  Proof.
    iIntros "Hapi Hprobe Hp Hw".
    iEval (rewrite as_ssize_spec_equiv) in "Hapi".
    iEval (rewrite occurred_spec_equiv) in "Hprobe".
    iPoseProof (Iris.Integer.run_conversion_probe (max_int ssize_t) payload raise_error runtime
      receiver exception_type pointer_value (ssize_entry convert) (probe_entry probe) p x w
      with "Hapi Hprobe Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out) "[_ $]".
  Qed.
End Integer.
