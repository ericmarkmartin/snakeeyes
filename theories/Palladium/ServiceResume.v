From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionRuns ExpressionProgress ExpressionFrame ExpressionOwnership
  ExpressionTyping ExpressionTraceOwnership ServiceSite.

(* When a caller needs a complete execution but has no particular
   suffix trace in mind, recover one from the all-successors typing.
   The bound is on the straight-line expression machine. No concrete
   service has to terminate for the continuation rule to apply. *)
Module ServiceResume.
Section Continuation.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable post : expression_result Id -> W -> Prop.
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation active := (active_roots table inputs).
  Local Notation caller := (input_roots table inputs).
  Local Notation typed := (expression_typed api table inputs γ heap policy post).
  Local Notation action := (instruction_effect api table inputs).
  Local Notation after := (ServiceSite.after api table inputs).

  Theorem resume stack op suffix mid answer t :
    typed stack (op :: suffix) mid ->
    action op stack mid answer t ->
    frame (result_roots answer ++ active stack) t (pending answer) ==∗
    ∃ out final, frame (result_roots out ++ caller) final (pending out) ∗
      ⌜post out final ∧ after stack op suffix answer t out final⌝.
  Proof.
    iIntros (Htyped Ha) "H". destruct answer as [v|e].
    - inversion Htyped as [|? ? ? ? _ Hnext _]; subst.
      have Hresume := Hnext v t Ha.
      iMod (resume_temporaries table inputs γ heap policy stack (arity op) v t with "H") as "H".
      iDestruct (typed_required _ _ _ _ _ _ _ _ _ _ Hresume with "H") as %Hsafe.
      destruct (expression_witness api table inputs _ _ _ _ Hsafe)
        as (k & out & [final err] & Htrace & Herr & Hpost).
      cbn [snd] in Herr. subst err.
      have Hpossible : after stack op suffix (Returned v) t out final.
      { by exists k,out,(final,pending out). }
      iMod (typed_replay _ _ _ _ _ _ _ _ _ _ _ _ Hresume Hpossible with "H") as "[H _]".
      iModIntro. iExists out,final. by iFrame.
    - have Hpossible : after stack op suffix (Raised e) t (Raised e) t.
      { by rewrite /ServiceSite.after expression_complete. }
      iMod (ServiceSite.leave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Htyped Ha Hpossible
        with "H") as "[H %Hpost]".
      iModIntro. iExists (Raised e),t. by iFrame.
  Qed.
End Continuation.

Section Frame.
  Context {W : Type} `{EqDecision Name, Countable Id, !objectsG Σ Id}.
  Variable body : expression_body Name Id.
  Variable api : expression_runtime W Id.
  Variable xs : list Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation table := (body_pool body).
  Local Notation inputs := (body_inputs xs).
  Local Notation frame := (protected_frame γ heap policy).
  Local Notation active := (active_roots table inputs).
  Local Notation caller := (input_roots table inputs).

  Theorem exact_frame prefix op suffix w stack mid answer t out final :
    lower_frame body xs = Some (prefix ++ op :: suffix) ->
    ServiceSite.before api table inputs prefix [] w stack mid ->
    expression_typed api table inputs γ heap policy
      (λ r u, r = tagged_exit ObjectValue out ∧ u = final) stack (op :: suffix) mid ->
    instruction_effect api table inputs op stack mid answer t ->
    frame (result_roots answer ++ active stack) t (pending answer) ==∗
    frame (result_roots (tagged_exit ObjectValue out) ++ caller) final (pending out) ∗
    ⌜frame_execution body api xs w out final⌝.
  Proof.
    iIntros (Hlower Hbefore Htyped Ha) "H".
    iMod (resume _ _ _ _ _ _ _ _ _ _ _ _ _ Htyped Ha with "H")
      as (r u) "[H %Hfacts]".
    destruct Hfacts as [[-> ->] Hrest].
    destruct (ServiceSite.compose _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hbefore Ha Hrest)
      as (k & s & σ & Htrace & -> & ->).
    have Hpending : pending (tagged_exit ObjectValue out) = pending out by destruct out.
    rewrite Hpending in Htrace. iEval (rewrite Hpending) in "H".
    iModIntro. iFrame. iPureIntro. by exists (prefix ++ op :: suffix),k.
  Qed.
End Frame.
End ServiceResume.
