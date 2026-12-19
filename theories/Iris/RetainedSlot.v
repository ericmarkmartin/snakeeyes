From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextEdge ExceptionFields
  ArgumentSwap RetainedSwap.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles RegisteredAlias
  RegisteredContext RegisteredHeap Realization RealizeHint RealizePublication ArgumentSwap.
Require SnakeEyes.Iris.ArgsSlot SnakeEyes.Iris.ExceptionSlot SnakeEyes.Iris.GuardedRelease
  SnakeEyes.Iris.ArgumentProtocol SnakeEyes.Iris.RetainedSwap.

Section Slots.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable write : W -> option Id -> W.
  Local Notation src := (owner site).
  Local Notation value w := (args m w src).
  Local Notation slot := (ExceptionSlot.value site m Args).
  Local Notation current w := (heap site (slot w)).
  Local Notation change w y := (write w (Some y)).
  Local Notation clean := (GuardedRelease.action γ η site slot).
  Local Notation reader := (getter γ η site slot).
  Local Notation setter := (ArgsSlot.setter γ η site m write clean).
  Local Notation drop := (ExceptionSlot.finish clean).
  Local Notation valid := (λ _ : option Id,True%type).
  Local Notation loan := (root γ src).
  Definition owned x v := (⌜v = Some x⌝ ∗ root γ x)%I.
  Definition state err w rs := storage γ η site slot w rs err.

  Lemma read w rs err :
    ⊢ RetainedSwap.read src valid loan owned (state err) reader w rs (value w).
  Proof.
    iIntros "Hp Hw".
    iPoseProof (run_getter γ η site slot w rs err with "Hw") as "H".
    iApply (run_wand reader with "H").
    iIntros (v) "(-> & Hx & Hw)". rewrite /owned. by iFrame.
  Qed.

  (* The displaced edge and the first getter's outstanding root
     contribute separate occurrences, even in a self-assignment. *)
  Lemma install w rs err y :
    slot (change w y) = Some y ->
    ⊢ RetainedSwap.write src y loan (root γ y) (state err) setter
      w (change w y) (save rs (value w)).
  Proof.
    iIntros (Hslot) "Hp Hy [Hw Hd]".
    iAssert (⌜live (current w) y⌝)%I as %Hlive.
    { iDestruct "Hw" as "[Hs _]". by iApply (root_live with "Hs Hy"). }
    iPoseProof (pin γ _ η w (save rs (value w)) err (Some y) Hlive with "Hw") as "H".
    iApply (run_wand (graph_pin γ) with "H"). iIntros (v) "(-> & Hcopy & Hw)".
    iPoseProof (RegisteredContext.run_swap γ η site slot write w (save rs (value w))
      err (Some y) Hslot with "[Hw Hd] Hcopy") as "H"; first by iFrame.
    iApply (run_wand (RegisteredContext.swap γ η site slot write) with "H").
    iIntros (v) "(-> & Hold & Hw)".
    iPoseProof (GuardedRelease.run_guarded γ η site slot (change w y)
      (save rs (value w)) err (value w) (saved _ _ _ _) with "Hold Hw") as "H".
    iApply (run_wand clean with "H"). iIntros (_) "Hw". by iFrame.
  Qed.

  Lemma release w rs err x :
    kept (current w) rs err x ->
    ⊢ RetainedSwap.release owned (state err) emp drop w rs x.
  Proof.
    iIntros (Hkeep v) "[-> Hx] Hw".
    iPoseProof (GuardedRelease.run_guarded γ η site slot w rs err x Hkeep
      with "Hx Hw") as "H".
    iApply (run_wand clean with "H"). by iIntros (_) "$".
  Qed.

  Theorem run_retained order w rs err y :
    slot (change w y) = Some y ->
    kept (current (change w y)) rs err (value w) ->
    loan -∗ root γ y -∗ state err w rs -∗
    calls reader setter drop valid order src y (λ v,loan ∗ root γ y ∗
      owned y v ∗ emp ∗ state err (change w y) (save rs y))%I.
  Proof.
    iIntros (Hslot Hkeep) "Hp Hy Hw".
    iApply (RetainedSwap.execute src y valid loan (root γ y) owned (state err)
      emp reader setter drop order w (change w y) rs (value w) y
      with "[] [] [] [] Hp Hy Hw").
    - iApply read.
    - by iApply install.
    - have Hsome : Some (value (change w y)) = Some y := Hslot.
      have Heq : value (change w y) = y by injection Hsome.
      by iPoseProof (read (change w y) (earlier order rs (value w)) err) as "H";
        iEval (rewrite Heq) in "H".
    - iApply release. by apply framed.
  Qed.

  Theorem retained order w rs err y :
    commit m Args src (Some y) w (change w y) ->
    release_field m err (value w) (change w y) (change w y) ->
    kept (current (change w y)) rs err (value w) ->
    loan -∗ root γ y -∗ whole γ η (current w) w rs err ==∗
      loan ∗ root γ y ∗ root γ y ∗
      ⌜Runtime.ArgumentSwap.swap m (λ _ _ a b,b = a) order src y w err y (change w y)⌝ ∗
      whole γ η (current (change w y)) (change w y) (save rs y) err.
  Proof.
    intros Hcommit Hstay Hkeep. rewrite !RegisteredHeap.focus.
    iIntros "Hp Hy [Hw Hrest]".
    iPoseProof (run_retained order w rs err y (proj1 (proj2 Hcommit)) Hkeep
      with "Hp Hy Hw") as "H".
    have Hdrop : realizable clean by apply GuardedRelease.realize.
    have Hfinish : realizable drop by apply realize_optional_binding; last apply realize_identity.
    iMod (ArgumentProtocol.realize reader setter drop valid src y order _
      (realize_getter _ _ _ _) (ArgsSlot.realize _ _ _ _ _ _ Hdrop) Hfinish
      with "H") as (v) "($ & $ & [_ $] & _ & Hw)".
    iModIntro. iSplit; first by iPureIntro; apply observation.
    by iFrame.
  Qed.
End Slots.
