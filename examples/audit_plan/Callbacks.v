From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BuildValue BuildGroup
  BuildSequence BuildPlan BuildUnits BuildTrace Audit AuditPlan.
From SnakeEyes.CAPI Require Import CString AsciiConversion BuildInput BuildPlan BuildHook AuditPlan.
From SnakeEyes.Examples.AuditPlan Require Import Code Proof.
Local Open Scope list_scope.

(* The same two callbacks may remain completely unused, or both run
   while constructing the tuple. A failed first callback does not
   prevent CPython from calling the second as part of cleanup. *)
Section Calls.
  Context `{!refinedcG Σ} {W O C E X : Type}.
  Variable audit : audit_model W O C E.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable a b : hook Σ W O E.
  Local Notation hs := [a;b].
  Local Notation p := (sequence hs).
  Local Notation vs := (values hs).
  Local Notation ks := (callback ++ callback).
  Local Notation valid := (ready runtime owned).
  Definition spelling := [79;38;79;38].

  Lemma fmt_ready f : name f spelling -∗ format f p.
  Proof.
    iIntros "Hf". iSplit.
    - iPureIntro. change (78 ∉ spelling). unfold spelling. set_solver.
    - iSplit; first done. iExact "Hf".
  Qed.

  Theorem wp_skip client entry s event f saved w :
    enabled audit w = false ->
    fntbl_entry client (impl_client_pair entry) -∗
    api audit m runtime receiver owned ks entry -∗
    name s event -∗ name f spelling -∗ ([∗ list] h ∈ hs, valid h) -∗ runtime w saved -∗
    WP call client (s,f,vs) {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ name s event ∗
      name f spelling ∗ ([∗ list] h ∈ hs, valid h) ∗ runtime w saved }}.
  Proof.
    iIntros (Hoff) "Hfn Hapi Hs Hf Hj Hw".
    iPoseProof (wp_pair audit m runtime receiver owned with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_disabled audit m runtime receiver owned ks client s f vs event p saved w
      Hoff with "Hclient Hs [Hf] [Hj] Hw") as "H".
    - done.
    - do 4 (constructor; first done). constructor.
    - by iApply fmt_ready.
    - by rewrite inputs.
    - iApply (wp_wand with "H"). iIntros (v) "($ & $ & [_ [_ $]] & Hj & $)". by rewrite inputs.
  Qed.

  Variable log : W -> list X.
  Variable drop : O -> E -> list X.
  Variable displace : E -> E -> list X.
  Variable watch : observer log drop displace (objects m) (replace_error m).

  Theorem wp_failure_trace client entry s event f saved w ts e events :
    enabled audit w = true ->
    Forall2 (records log) [body a;body b] ts ->
    failure drop displace [] ts = Some (e,events) ->
    fntbl_entry client (impl_client_pair entry) -∗
    api audit m runtime receiver owned ks entry -∗
    name s event -∗ name f spelling -∗ ([∗ list] h ∈ hs, valid h) -∗ runtime w saved -∗
    WP call client (s,f,vs) {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗ name s event ∗
      name f spelling ∗ ([∗ list] h ∈ hs, back h) ∗ ∃ mid final,
        ⌜log mid = log w ++ events ∧
          match saved with None => final = mid | Some old => release_saved audit old e mid final end⌝ ∗
        runtime final (Some e) }}.
  Proof.
    iIntros (Hon Hlog Hpredict) "Hfn Hapi Hs Hf Hj Hw".
    have Htrace : records log (build m p) (Raised e,events) :=
      predict log drop displace (objects m) (replace_error m) watch TuplePayload
        [body a;body b] ts e events Hlog Hpredict.
    iPoseProof (wp_pair audit m runtime receiver owned with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_failure audit m runtime receiver owned ks client s f vs event p saved w
      Hon with "Hclient Hs [Hf] [Hj] Hw") as "H".
    - done.
    - intros x mid Hx. by destruct (Htrace _ _ _ Hx).
    - done.
    - do 4 (constructor; first done). constructor.
    - by iApply fmt_ready.
    - by rewrite inputs.
    - iApply (wp_wand with "H"). iIntros (v) "($ & $ & [_ [_ $]] & Hback & H)".
      iEval (rewrite outputs) in "Hback". iFrame "Hback".
      iDestruct "H" as (err mid final [Hbuild Hsaved]) "Hw".
      destruct (Htrace _ _ _ Hbuild) as [[= ->] Hdone].
      iExists mid,final. by iFrame.
  Qed.
End Calls.
