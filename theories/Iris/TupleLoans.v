From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseUnits.
From SnakeEyes.Iris Require Import Contract ParseUnits BindingScope.

Section Tuple.
  Context {Σ : gFunctors} {W O A Y E H D F : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive packed : H -> O -> iProp Σ.
  Variable public private : A -> D -> cell_state Y -> iProp Σ.
  Variable name : F -> text -> iProp Σ.

  (* The internal receiver can include references for each tuple
     position. The closing rule must also work with a pending exception,
     in any world that the conversion loop can return. *)
  Definition supply : iProp Σ :=
    (□ ∀ h t w, receive h t -∗ runtime w None ==∗ packed h t ∗ runtime w None ∗
      (∀ after err, packed h t -∗ runtime after err ==∗ receive h t ∗ runtime after err))%I.

  (* A destination may itself carry converter contracts whose receiver
     changed. Preserve enough evidence to restore them for any final
     slot state, including a partial write or a cleared output. *)
  Definition adapt : iProp Σ :=
    (□ ∀ a d, public a d Unchanged -∗ private a d Unchanged ∗
      (∀ s, private a d s -∗ public a d s))%I.

  Lemma adapt_all us ds :
    adapt -∗ fresh public us ds -∗ fresh private us ds ∗
      (∀ states, slots private us ds states -∗ slots public us ds states).
  Proof.
    revert ds. induction us as [|a us IH]; intros [|d ds]; iIntros "#Ha H";
      try by iDestruct "H" as "[]".
    - iSplitL "H"; first done. by iIntros ([|s ss]) "$".
    - iDestruct "H" as "[Hfirst Hrest]".
      iDestruct ("Ha" with "Hfirst") as "[Hfirst Hback]".
      iDestruct (IH ds with "Ha Hrest") as "[Hrest Hreturn]".
      iSplitL "Hfirst Hrest"; first iSplitL "Hfirst"; [done|done|].
      iIntros ([|s states]) "H"; first done. iDestruct "H" as "[Hfirst Hrest]".
      iSplitL "Hfirst Hback"; [by iApply "Hback"|by iApply "Hreturn"].
  Qed.

  Theorem expose action domain worker :
    supply -∗ adapt -∗
    positional_spec_for runtime private name packed action domain worker -∗
    positional_spec_for runtime public name receive action domain (scoped worker).
  Proof.
    iIntros "#Hopen #Hadapt #Hparse !>" (h f ds t us n bytes w Hvalid) "Hi Hf Hds Hw".
    iMod ("Hopen" with "Hi Hw") as "(Hi & Hw & Hclose)".
    iDestruct (adapt_all with "Hadapt Hds") as "[Hds Hrestore]". iModIntro.
    iPoseProof ("Hparse" $! h f ds t us n bytes w with "[] Hi Hf Hds Hw") as "H";
      first by iPureIntro.
    iApply (run_wand with "H"). iIntros (r) "(Hi & Hf & H)".
    iDestruct "H" as (after Hstep) "[Hs Hw]".
    iMod ("Hclose" with "Hi Hw") as "[Hi Hw]".
    iModIntro. iFrame "Hi Hf". iExists after. iFrame "Hw".
    iSplit; [by iPureIntro|by iApply "Hrestore"].
  Qed.

  Theorem expose_in_place action domain worker :
    absorbs_updates worker ->
    supply -∗ adapt -∗
    positional_spec_for runtime private name packed action domain worker -∗
    positional_spec_for runtime public name receive action domain worker.
  Proof.
    iIntros (Hstable) "Hopen Hadapt Hparse".
    iPoseProof (expose action domain worker with "Hopen Hadapt Hparse") as "#H".
    iIntros "!>" (h f ds t us n bytes w Hvalid) "Hi Hf Hds Hw".
    iEval (rewrite -(Hstable _ _)).
    iApply ("H" with "[] Hi Hf Hds Hw"). by iPureIntro.
  Qed.
End Tuple.
