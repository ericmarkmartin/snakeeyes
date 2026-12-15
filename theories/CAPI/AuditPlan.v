From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text TuplePack BuildValue BuildPlan BuildUnits Audit AuditPlan.
From SnakeEyes.Iris Require Import Contract AuditPlan.
From SnakeEyes.CAPI Require Import Forward Binding Status AsciiConversion BuildInput Vararg BuildCall BuildPlan.
Local Open Scope list_scope.

Definition call (entry : loc) (a : format_arg * format_arg * list val) :=
  Call (Val entry) (Val <$> (val_of_loc a.1.1.1 :: val_of_loc a.1.2.1 :: a.2)).

Section Calls.
  Context {W O C E : Type} `{!refinedcG Σ}.
  Variable audit : audit_model W O C E.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation tree := (plan (BuildPlan.input Σ W O E)).
  Local Notation pack := (TuplePack.pack (tuples (objects m))).
  Local Notation pre := (before runtime receiver owned).
  Local Notation post := (after receiver).
  Variable kinds : list kind.

  Definition format f (p : tree) :=
    (⌜allowed (render spelling p)⌝ ∗ fmt f p)%I.

  Definition api entry :=
    AuditPlan.spec audit pack runtime name format (BuildCall.physical args kinds)
      pre post (build m) (int_binding status_code (call entry)).

  Definition operation event (p : tree) := AuditPlan.run audit pack event (nonempty p) (build m p).
  Definition returned := AuditPlan.back audit pre post.

  Theorem wp_forward_call event fmt_name names client entry :
    length names = length kinds ->
    forwards ((event,PtrOp) :: params fmt_name names kinds) entry ->
    fntbl_entry client (forwarder ((event,PtrOp) :: params fmt_name names kinds) entry) -∗
    api entry -∗ api client.
  Proof.
    iIntros (Hlen Hforward) "#Hfn #Hapi !>". iIntros (s f vs ev p saved w) "Hs Hf %Hv Hin Hw".
    iApply (wp_forward ((event,PtrOp) :: params fmt_name names kinds) client entry
      (val_of_loc s.1 :: val_of_loc f.1 :: vs) with "Hfn"); first done.
    - constructor; first apply pointer_arg. constructor; first apply pointer_arg.
      destruct Hv as [Hshape Htypes]. by eapply all_typed; eauto.
    - by iApply ("Hapi" $! s f vs ev p saved w with "Hs Hf [//] Hin Hw").
  Qed.

  Theorem wp_call entry s f vs event p saved w :
    shape p = kinds -> Forall2 denotes vs (args p) ->
    api entry -∗ name s event -∗ format f p -∗ pre p -∗ runtime w saved -∗
    WP call entry (s,f,vs) {{ v, ∃ out final,
      ⌜val_to_Z v i32 = Some (encode_result status_code (-1) out).1 ∧
        operation event p saved w out final⌝ ∗ name s event ∗ format f p ∗
      returned p w ∗ runtime final (indicator saved out) }}.
  Proof.
    iIntros (Hshape Hv) "#Hapi Hs Hf Hin Hw".
    iPoseProof ("Hapi" $! s f vs event p saved w with "Hs Hf [] Hin Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hr) "H".
    iDestruct "H" as (final Hrun) "(Hs & Hf & _ & Hback & Hw)". iExists out,final. by iFrame.
  Qed.

  Theorem wp_disabled entry s f vs event p saved w :
    enabled audit w = false -> shape p = kinds -> Forall2 denotes vs (args p) ->
    api entry -∗ name s event -∗ format f p -∗ pre p -∗ runtime w saved -∗
    WP call entry (s,f,vs) {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ name s event ∗ format f p ∗
      pre p ∗ runtime w saved }}.
  Proof.
    iIntros (Hoff Hshape Hv) "Hapi Hs Hf Hin Hw".
    iPoseProof (wp_call entry s f vs event p saved w Hshape Hv
      with "Hapi Hs Hf Hin Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out final [Hr Hrun]) "(Hs & Hf & Hback & Hw)".
    apply (skipped _ _ _ _ _ _ _ _ _ Hoff) in Hrun as [-> ->].
    iEval (rewrite /returned /back /used Hoff) in "Hback". by iFrame.
  Qed.

  Theorem wp_failure entry s f vs event p saved w :
    enabled audit w = true -> nonempty p = true ->
    (∀ x mid, ¬ build m p w (Returned x) mid) ->
    shape p = kinds -> Forall2 denotes vs (args p) ->
    api entry -∗ name s event -∗ format f p -∗ pre p -∗ runtime w saved -∗
    WP call entry (s,f,vs) {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      name s event ∗ format f p ∗ post p ∗ ∃ e mid final,
      ⌜build m p w (Raised e) mid ∧
        match saved with None => final = mid | Some old => release_saved audit old e mid final end⌝ ∗
      runtime final (Some e) }}.
  Proof.
    iIntros (Hon Hne Hfail Hshape Hv) "Hapi Hs Hf Hin Hw".
    iPoseProof (converter_failure audit pack runtime name format (BuildCall.physical args kinds)
      pre post (build m) (int_binding status_code (call entry)) s f vs event p saved w
      Hon Hne Hfail with "Hapi Hs Hf [] Hin Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hr) "H".
    iDestruct "H" as (e mid final [-> Hrun]) "(Hs & Hf & _ & Hback & Hw)".
    iFrame "Hs Hf Hback". iSplit; first done. iExists e,mid,final. by iFrame.
  Qed.
End Calls.
