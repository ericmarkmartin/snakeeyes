From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import ReserveFields BufferRequest VectorDispatchFrame
  CheckCall RecursiveCall MakeTpCallFrame MakeTpCallFinish MakeTpCallInvoke
  MakeTpCallTuple MakeTpCall.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition mt_context := abstract_bytes " while calling a Python object".

Section NoArgs.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable check : effect W unit E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable entered : iProp Σ.
  Variable e : mt_symbols.
  Variable t rt : loc.
  Variable share : Qp.

  Definition mt_checks :=
    (recursion_enter check runtime nested entered (mt_enter e) t (mt_message e) mt_context ∗
     recursion_leave runtime nested entered (mt_leave e) t ∗
     check_spec runtime owned t (mt_check e))%I.

  (* The continuation consumes the result after leaving recursion,
     releasing the immortal tuple and checking the return protocol.
     Either the exact result pointer or the exact NULL bytes survive. *)
  Definition mt_reply (Φ : val -> iProp Σ) r :=
    (mt_empty rt share ∗ ∃ out after,
       new_ref_result nested owned out after r ∗
       (mt_empty rt share -∗ new_ref_result runtime owned out after r -∗ Φ r))%I.

  Definition mt_service p target w (Φ : val -> iProp Σ) :=
    ((∀ err after, ⌜check w (Raised err) after⌝ -∗
       mt_empty rt share -∗ runtime after (Some err) -∗ Φ (val_of_loc NULL_loc)) ∧
     (∀ mid, ⌜check w (Returned tt) mid⌝ -∗
       mt_empty rt share -∗ nested mid None -∗
       WP mt_callback target p (empty_tuple rt) {{ mt_reply Φ }}))%I.

  Lemma mt_restore_result out after v :
    new_ref_result nested owned out after v -∗
    ⌜is_Some (val_to_loc v)⌝ ∗ nested after (pending out) ∗
    (runtime after (pending out) -∗ new_ref_result runtime owned out after v).
  Proof.
    destruct out as [z|err].
    - iIntros "[Href $]". iDestruct "Href" as (r [Hv Hnz]) "Hz".
      iSplit; first by eauto. iIntros "$". iExists r. by iFrame.
    - iIntros "[%Hv $]". iSplit; first by eauto. by iIntros "$".
  Qed.

  (* The guard must run before the callback loan is used. If the
     guard rejects, still release and validate the pending error. *)
  Lemma mt_check_noargs a dealloc test p target w Φ :
    mt_tuple_entries e a rt dealloc test -∗ mt_checks -∗ runtime w None -∗
    mt_empty rt share -∗ mt_service p target w Φ -∗
    mt_guard e t p (empty_tuple rt) target Φ.
  Proof.
    iIntros "#Htuple (#Henter & #Hleave & #Hcheck) Hw Hcount Hservice".
    iDestruct ("Henter" with "Hw") as (q) "[Hmsg Hcall]".
    iApply (wp_wand with "(Hcall Hmsg)"). iIntros (v) "Hdepth".
    iDestruct "Hdepth" as (n Hv) "Hdepth". iExists n. iSplit; first done.
    destruct (decide (n = 0)) as [->|Hreject].
    - iDestruct "Hdepth" as (mid Hmid) "[Htoken Hw]".
      iDestruct "Hservice" as "[_ Hinvoke]".
      iApply (wp_wand with "(Hinvoke [] Hcount Hw)"); first done.
      iIntros (r) "[Hcount Hresult]".
      iDestruct "Hresult" as (out after) "[Hnew Hnext]".
      iDestruct (mt_restore_result with "Hnew") as "(%Hr & Hw & Hrestore)".
      iSplit; first done.
      iApply (wp_wand with "(Hleave Htoken Hw)"). iIntros (ignored) "Hw".
      iApply (mt_release_empty with "Htuple Hcount"). iIntros "Hcount".
      iApply (wp_wand with "(Hcheck (Hrestore Hw))"). iIntros (s) "[-> Hnew]".
      by iApply ("Hnext" with "Hcount Hnew").
    - iEval (rewrite (bool_decide_true _ Hreject)) in "Hdepth".
      iDestruct "Hdepth" as (err after Herr) "Hw".
      iDestruct "Hservice" as "[Hreject _]".
      iApply (mt_release_empty with "Htuple Hcount"). iIntros "Hcount".
      iPoseProof ("Hcheck" $! p (val_of_loc NULL_loc) (Raised err) after with "[Hw]") as "Hresult".
      { iFrame. by iPureIntro; apply val_to_of_loc. }
      iApply (wp_wand with "Hresult"). iIntros (r) "[-> [_ Hw]]". by iApply ("Hreject" with "[] Hcount Hw").
  Qed.

  Theorem wp_mt_noargs api a dealloc test p typ target n w Φ :
    val_to_Z n i64 = Some 0 ->
    mt_entries e api -∗ mt_tuple_entries e a rt dealloc test -∗ mt_checks -∗
    mt_slot p typ (Some target) -∗ mt_empty rt share -∗ runtime w None -∗
    (mt_slot p typ (Some target) -∗ mt_service p target w Φ) -∗
    WP vector_invoke api t p NULL_loc n NULL_loc {{ Φ }}.
  Proof.
    iIntros (Hn) "Hfn #Htuple Hchecks Hslot Hcount Hw Hservice".
    iApply (wp__PyObject_MakeTpCall _ _ _ _ _ _ _ _ Hn with "Hfn").
    iExists typ, (Some target). iFrame "Hslot". iIntros "Hslot".
    iApply (mt_package_empty _ _ _ _ _ _ _ _ _ _ _ _ Hn with "Htuple Hcount").
    iIntros "Hcount".
    by iApply (mt_check_noargs with "Htuple Hchecks Hw Hcount (Hservice Hslot)").
  Qed.
End NoArgs.
