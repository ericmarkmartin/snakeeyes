From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Methods VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Ternary Reference VectorCall.
From SnakeEyes.CPython Require Import Thread VectorFields VectorBridge MakeTpCallNoArgs
  BoundArguments BoundVectorLoan BoundEntry.

Section Callbacks.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable resolve : W -> Id -> option addr.

  Definition bc_result p a f args w v :=
    (receiver p f ∗ receiver a args ∗
      object_post runtime owned (apply_call (calls m) f (Some args) None w) v)%I.

  (* The no-keywords route uses exactly the same callback contract as
     PyObject_Vectorcall. Build the vector frame from the tuple bytes
     and restore all loans in the callback's post-state. *)
  Lemma bc_selected p a f args fn w :
    dispatch (calls m) w f = VectorCall -> resolve w f = Some fn ->
    vector_callbacks m runtime receiver owned address resolve -∗
    bc_unpack m runtime receiver address a f args w -∗
    receiver p f -∗ receiver a args -∗ runtime w None -∗
    ∃ q xs, PrependCopy.pp_tuple a q xs ∗
      bc_direct (fn_loc fn) p a q xs (bc_result p a f args w).
  Proof.
    iIntros (Hroute Hresolve) "#Hcall Hopen Hp Ha Hw".
    iDestruct ("Hopen" with "Ha Hw") as
      (q xs [Hq [Hready Hpacked]]) "(Htuple & Hrefs & Hw & Hclose)".
    iAssert (⌜Z.of_nat (length xs) < VectorCount.offset_bit⌝)%I as %Hlen.
    { by iApply (bc_count with "Htuple"). }
    iExists q, (address <$> xs). iFrame "Htuple". iApply bc_lend.
    iIntros (u Hu) "Harray".
    iPoseProof ("Hcall" $! fn p (bc_vector_frame a q u) f None (VectorArgs xs []) w
      with "[] [] Hp [Hrefs Harray] Hw") as "Hinvoke"; [done|done| |].
    { rewrite bc_arguments; [by iFrame|done|done|done]. }
    iApply (wp_wand with "Hinvoke"). iIntros (r) "(Hp & Hparams & Hout)".
    iEval (rewrite (bc_arguments _ _ _ _ _ _ Hq Hlen Hu)) in "Hparams".
    iDestruct "Hparams" as "[Hrefs $]". iIntros "Htuple".
    iDestruct "Hout" as (out after Hrun) "Hnew".
    iDestruct (mt_restore_result runtime runtime owned with "Hnew") as "(_ & Hw & Hrestore)".
    iDestruct ("Hclose" with "Htuple Hrefs Hw") as "[Ha Hw]".
    iFrame "Hp Ha". iExists out, after. iSplit; last by iApply "Hrestore".
    iPureIntro. rewrite /apply_call Hroute. split; first by apply Hpacked.
    by destruct out.
  Qed.

  Theorem wp_PyObject_Call_vector env mt dict vector api size get client t p a f args w :
    dispatch (calls m) w f = VectorCall ->
    bc_public env mt dict vector api size get client -∗ thread_get runtime get t -∗
    vector_target_access m runtime receiver resolve -∗
    vector_callbacks m runtime receiver owned address resolve -∗
    bc_unpack m runtime receiver address a f args w -∗
    receiver p f -∗ receiver a args -∗ runtime w None -∗
    WP call_three client p (val_of_loc a) NULL_loc {{ bc_result p a f args w }}.
  Proof.
    iIntros (Hroute) "Hapi Hget #Htarget #Hcallbacks Hopen Hp Ha Hw".
    iApply (wp_bound_public with "Hapi Hget Hw").
    iIntros "Hw". iDestruct ("Htarget" with "Hp Hw") as "[%Hresolve Hfields]".
    destruct (proj2 Hresolve Hroute) as [fn Hfn].
    iEval (rewrite Hfn) in "Hfields".
    iDestruct "Hfields" as (info) "[Hfields Hclose]".
    iExists fn, info. iFrame "Hfields". iIntros "Hfields".
    iDestruct ("Hclose" with "Hfields") as "[Hp Hw]".
    by iApply (bc_selected _ _ _ _ _ _ Hroute Hfn with "Hcallbacks Hopen Hp Ha Hw").
  Qed.
End Callbacks.
