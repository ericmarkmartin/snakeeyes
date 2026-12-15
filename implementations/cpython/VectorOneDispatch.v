From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Methods Calls VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Reference VectorCount VectorCall.
From SnakeEyes.CPython Require Import Probe VectorFields VectorDispatchFrame
  VectorDispatch VectorBridge VectorOneFrame.

Definition oa_ordinary s := VectorFrame (oa_values s) (i2v 1 u64) NULL_loc (1/2) None.

Section Dispatch.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable t : loc.
  Variable resolve : W -> Id -> option addr.
  Local Notation arg x := (live_argument receiver (address x) (Some x)).
  Local Notation single x := (VectorArgs [x] []).

  (* CPython sets the offset bit for this call despite leaving args[-1]
     uninitialized. Preserve arbitrary bytes on return, including when
     raising. The callback has no typed pointer value for this slot. *)
  Definition onearg_callbacks : iProp Σ :=
    (□ ∀ fn p f x s bytes raw w,
      ⌜resolve w f = Some fn⌝ -∗ ⌜live (heap_of m w) x⌝ -∗
      ⌜val_to_Z raw u64 = Some (encode_count 1 true)⌝ -∗
      receiver p f -∗ arg x -∗ oa_array s bytes (address x) -∗ runtime w None -∗
      WP vector_public (fn_loc fn) p (oa_values s) raw NULL_loc {{ v,
        receiver p f ∗ arg x ∗ oa_array s bytes (address x) ∗
          object_post runtime owned (call_function (methods m) f [x] w) v }})%I.

  Lemma wp_onearg_dispatch p f x s bytes raw w :
    live (heap_of m w) x -> val_to_Z raw u64 = Some (encode_count 1 true) ->
    vd_entries runtime owned env t -∗ vector_target_access m runtime receiver resolve -∗
    onearg_callbacks -∗ vector_fallback m runtime receiver owned address env t resolve -∗
    receiver p f -∗ arg x -∗ oa_array s bytes (address x) -∗ runtime w None -∗
    WP vector_invoke (vc_dispatch env) t p (oa_values s) raw NULL_loc {{ v,
      receiver p f ∗ arg x ∗ oa_array s bytes (address x) ∗
      object_post runtime owned (direct m f (single x) w) v }}.
  Proof.
    iIntros (Hlive Hraw) "Hentries #Haccess #Hcallback #Hfallback Hp Hx Hargs Hw".
    iDestruct ("Haccess" with "Hp Hw") as "[%Hroute Hfields]".
    iDestruct "Hfields" as (info) "[Hview Hclose]".
    iApply (wp__PyObject_VectorcallTstate _ _ _ _ _ _ _ _ _ _ Hraw with "Hentries").
    iExists (resolve w f), info. iFrame "Hview". iIntros "Hview".
    iDestruct ("Hclose" with "Hview") as "[Hp Hw]".
    destruct (resolve w f) as [fn|] eqn:Htarget.
    - have Hvector : dispatch (calls m) w f = VectorCall by apply Hroute; eexists.
      iPoseProof ("Hcallback" $! fn p f x s bytes raw w with
        "[] [] [] Hp Hx Hargs Hw") as "Hcall"; try done.
      iApply (wp_wand with "Hcall"). iIntros (r) "(Hp & Hx & Hargs & Hpost)".
      iDestruct "Hpost" as (out after Hrun) "Hnew".
      iExists out, after. iFrame "Hnew". iIntros "Hnew". iFrame "Hp Hx Hargs".
      iExists out, after. iFrame. iPureIntro. split; first done.
      destruct out; [by rewrite Hvector|done].
    - have Hordinary : dispatch (calls m) w f ≠ VectorCall by rewrite -Hroute.
      iIntros (n Hn).
      iDestruct "Hargs" as "[Hscratch Hcell]".
      iAssert (arguments receiver address FunctionEntry (oa_ordinary s) None (single x))
        with "[Hcell Hx]" as "Hargs".
      { rewrite /arguments /=. iFrame. by iPureIntro; repeat split. }
      iPoseProof ("Hfallback" $! p (oa_ordinary s) f None (single x) w n with
        "[] [] [] [] [] Hp Hargs Hw") as "Hcall"; try done.
      { iPureIntro. by apply single_ready. }
      iApply (wp_wand with "Hcall"). iIntros (r) "(Hp & (_ & _ & [Hx _] & Hcell) & Hpost)".
      rewrite /oa_array. iFrame. by iDestruct "Hx" as "[$ _]".
  Qed.
End Dispatch.
