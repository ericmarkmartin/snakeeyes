From SnakeEyes.Runtime Require Import Result Effects Length Truth.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Decision DecisionTrace TruthTest TruthRun
  TruthPriority MeasuredUpdate.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Truth Size.
From SnakeEyes.CPython Require Import TruthCode TruthOps TruthDispatch Truth SizeDispatch Size.
From SnakeEyes.Examples.Length Require Import Code Proof.

(* The C result and the Palladium trace see the same world at each
   call. A truth method may change the result of the subsequent
   length lookup. Neither method table has to survive that call. *)
Section Result.
  Context {Σ : gFunctors} {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : unit -> runtime_action W Id bool.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.

  Definition guarded_reply p x w v : iProp Σ :=
    (∃ k out after,
      ⌜decision_run m ask (enter [x] [] guarded_length) (w,None)
        k out (after,pending_error out)⌝ ∗
      ⌜val_to_Z v ssize_t = Some (encode_result id (-1) out).1⌝ ∗
      receiver p x ∗ runtime after (pending_error out))%I.
End Result.

Section Pair.
  Context `{!refinedcG Σ} {W Id Slot Method F : Type}.
  Variable truth_slots : W -> Id -> option Method * option Method.
  Variable test : Method -> runtime_action W Id bool.
  Variable count : Method -> runtime_action W Id (length_value (max_int ssize_t)).
  Variable invoke : Slot -> runtime_action W Id (length_value (max_int ssize_t)).
  Variable callback : F -> runtime_action W Id unit.
  Variable payload : Z -> runtime_action W Id Id.
  Variable exception : W -> Id -> Prop.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Local Notation ask := (ask_truth truth_slots test count).
  Local Notation model lookup missing :=
    (RuntimeModel (max_int ssize_t) lookup missing invoke callback payload exception).

  Theorem wp_guarded_pair lookup missing client truth size p x w :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    truth_spec truth_slots test count runtime receiver IsTrue truth -∗
    size_spec lookup missing invoke runtime receiver size -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ guarded_reply (model lookup missing) ask runtime receiver p x w }}.
  Proof.
    iIntros "Hclient #Htruth #Hsize Hp Hw".
    iApply (wp_client_guarded_length with "Hclient").
    iApply (wp_wand with "(Htruth Hp Hw)"). iIntros (v) "H".
    iDestruct "H" as (r mid Htest) "H".
    destruct r as [[|]|e]; iDestruct "H" as "(%Hv & Hp & Hw)".
    - iExists 1. iSplit; first done. iRight. iSplit; first done.
      iApply (wp_wand with "(Hsize Hp Hw)"). iIntros (u) "H".
      iDestruct "H" as (n err after Hu Hcall) "[Hp Hw]".
      destruct Hcall as (out & Hlength & Hencode).
      iExists 2%nat, (Language.length_result out), after. iSplit.
      + iPureIntro. apply guarded_length_run. exists (Returned true), mid. split; first done.
        split; first done. by exists out.
      + destruct out; inversion Hencode; subst; by iFrame.
    - iExists 0. iSplit; first done. iLeft. iSplit; first by iLeft.
      iIntros (u Hu). iExists 2%nat, (Returned 0), mid. iFrame.
      iSplit; last done. iPureIntro. apply guarded_length_run. by exists (Returned false), mid.
    - iExists (-1). iSplit; first done. iLeft. iSplit; first by iRight.
      iIntros (u Hu). iExists 1%nat, (Raised e), mid. iFrame.
      iSplit; last done. iPureIntro. apply guarded_length_run. by exists (Raised e), mid.
  Qed.

  (* The two physical dispatchers may select different methods,
     for example through mapping and sequence slots respectively. *)
  Theorem wp_guarded_dispatch slots fail bool_code len_code slot_code
      tenv senv client truth size p x w :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    truth_heap truth_slots bool_code len_code runtime receiver tenv -∗
    truth_handlers truth_slots bool_code len_code test count runtime receiver -∗
    fntbl_entry truth (truth_body tenv) -∗ fntbl_entry (type_api tenv) impl_Py_TYPE -∗
    dependencies slots slot_code fail invoke runtime receiver senv -∗
    fntbl_entry size (size_body ObjectSize senv) -∗
    fntbl_entry (mapping_size senv) (size_body MappingSize senv) -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ guarded_reply
      (model (Size.lookup slots ObjectSize) (Size.missing slots fail ObjectSize))
      ask runtime receiver p x w }}.
  Proof.
    iIntros "Hclient Hheap Hhandlers Htruth Htype Hdeps Hsize Hmap Hp Hw".
    iPoseProof (wp_truth_export truth_slots bool_code len_code test count runtime receiver
      tenv IsTrue truth truth with "Hheap Hhandlers Htruth Htype []") as "Ht"; first done.
    iPoseProof (wp_PyObject_Size slots slot_code fail invoke runtime receiver senv size
      with "Hdeps Hsize Hmap") as "Hs".
    iApply (wp_guarded_pair with "Hclient Ht [Hs] Hp Hw").
    by rewrite size_spec_equiv.
  Qed.
End Pair.
