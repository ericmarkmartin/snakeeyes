From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction TuplePack
  BuildValue BuildDrain BuildGroup BuildSequence BuildPlan BuildUnits.
From SnakeEyes.CAPI Require Import Reference CString BuildInput BuildConverter BuildPlan.
From SnakeEyes.Examples.BuildGroups Require Import Code Proof.
Local Open Scope list_scope.

Section Pair.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation core := (BuildUnits.objects m).
  Local Notation constructors := (construction (tuples core)).
  Local Notation actual := (BuildPlan.input Σ W O E).
  Local Notation live p x := (live_argument owned p (Some x)).

  Definition pair p x q y : plan actual :=
    Block ListGroup
      (Arg (Object NCode p (Some x)) (Arg (Object NCode q (Some y)) EndPlan)) EndPlan.

  Lemma installed p x q y w list after :
    build m (pair p x q y) w (Returned list) after <->
    complete_build constructors ListPayload [x;y] w (Returned list) after.
  Proof. exact (list_returned core (replace_error m) [x;y] w list after). Qed.

  Lemma dropped p x q y w e after :
    build m (pair p x q y) w (Raised e) after <->
    exists original mid, create constructors ListPayload 2 w (Raised original) mid /\
      ignore_arguments core [(Transfer,x);(Transfer,y)] mid original e after.
  Proof.
    change (group core (replace_error m) (storage core ListPayload) (transfers [x;y]) w (Raised e) after <->
      exists original mid, create constructors ListPayload 2 w (Raised original) mid /\
        ignore_arguments core [(Transfer,x);(Transfer,y)] mid original e after).
    rewrite make_values. split.
    - intros (err & mid & [_ H] & Hignore). by exists err,mid.
    - intros (err & mid & H & Hignore). by exists err,mid.
  Qed.

  (* The same address can occur twice, but the caller must supply two
     strong references. Neither is returned as a separate reference. *)
  Theorem wp_list_pair client entry f p x q y w :
    fntbl_entry client (impl_client_objects entry) -∗
    api m runtime receiver owned Proof.objects entry -∗
    cstring_fraction f.1 f.2 [91;78;78;93] -∗ live p x -∗ live q y -∗ runtime w None -∗
    WP build_call client (f,[val_of_loc p;val_of_loc q]) {{ v,
      cstring_fraction f.1 f.2 [91;78;78;93] ∗
      ((∃ result after, ⌜complete_build constructors ListPayload [x;y] w (Returned result) after ∧
           contents (Construction.arrays constructors) ListPayload after result = Some [x;y]⌝ ∗
         optional_ref owned (Some result) v ∗ runtime after None) ∨
       (∃ err mid e after,
         ⌜create constructors ListPayload 2 w (Raised err) mid ∧
           ignore_arguments core [(Transfer,x);(Transfer,y)] mid err e after⌝ ∗
         optional_ref owned None v ∗ runtime after (Some e))) }}.
  Proof.
    iIntros "Hfn Hapi Hf Hx Hy Hw".
    iPoseProof (wp_objects m runtime receiver owned with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_build m runtime receiver owned Proof.objects client f
      [val_of_loc p;val_of_loc q] (pair p x q y) w with "Hclient [Hf] [Hx Hy] Hw") as "H".
    - done.
    - constructor; first done. by constructor.
    - iSplit; first done. iExact "Hf".
    - rewrite /before /pair /=. by iFrame.
    - iApply (wp_wand with "H"). iIntros (v) "([_ Hf] & _ & H)".
      iFrame "Hf". iDestruct "H" as ([result|e] after Hstep) "[Href Hw]".
      + apply installed in Hstep. iLeft. iExists result,after. iFrame.
        iPureIntro. split; first done. by destruct Hstep as (mid & _ & _ & Hitems).
      + apply dropped in Hstep as (err & mid & Halloc & Hrelease).
        iRight. iExists err,mid,e,after. by iFrame.
  Qed.
End Pair.
