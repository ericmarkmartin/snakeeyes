From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Contract Methods Interop.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP StackWP
  PrimitiveJob Phases PhaseWP StageJob DispatchFollow HeldCalls.

(* Every input occurrence has a loan. Each successful result adds
   one independent local, even if it aliases an input or an earlier
   result. Return ownership of x on success. On failure its original
   root stays in the caller and the runtime owns the pending error. *)
Section Caller.
  Context {W Id E Frame Native C K : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable p : procedures W Id E Frame Native C K.
  Variable m : call_semantics W Id E Frame Native.
  Variable δ : gname.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation shared := (physical δ runtime).
  Local Notation refs := (positional_refs hold).
  Local Notation linked := (call_spec m shared hold (stack_call p δ)).
  Variable x : Id.

  Definition held_owner (r : api_result Id E) :=
    match r with Returned y => hold y | Raised _ => hold x end.

  Definition held_post calls saved w (out : Held.answer Id E) :=
    (∃ t, ⌜Held.execute (call m) x calls saved w out t⌝ ∗
      held_owner out.2 ∗ refs (Held.inputs calls) ∗ refs out.1 ∗ shared t (Held.status out))%I.

  Theorem wp_held calls saved w :
    linked -∗ hold x -∗ refs (Held.inputs calls) -∗ refs saved -∗ shared w None -∗
    job_wp δ (Held.job p x calls saved) (held_post calls saved w).
  Proof.
    induction calls as [|[f xs] more IH] in saved,w |- *.
    - iIntros "_ Hx Hin Hsaved Hrt".
      iApply (sequential_done (primitive_machine (λ (_ : W * option E)
        (_ : Held.answer Id E) _,False)) δ (saved,Returned x)).
      iExists w. by iFrame.
    - iIntros "#Hcalls Hx Hin Hsaved Hrt".
      iEval (rewrite /Held.inputs -/Held.inputs /positional_refs big_sepL_cons big_sepL_app)
        in "Hin".
      iDestruct "Hin" as "(Hf & Hargs & Hmore)".
      iPoseProof (dispatch_closed p δ m runtime hold with "Hcalls") as "#H".
      iApply wp_stage_job.
      iApply (run_wand with "(H Hf Hargs Hrt)"). iIntros ([y|e]) "Hr".
      + iDestruct "Hr" as (mid Hfirst) "((Hf & Hargs & Hy) & Hu)".
        iPoseProof (IH (y::saved) mid with "Hcalls Hx Hmore [Hy Hsaved] Hu") as "Hnext".
        { rewrite /positional_refs big_sepL_cons. by iFrame. }
        iApply (sequential_wand with "Hnext"). iIntros (out) "Hout".
        iDestruct "Hout" as (t Htail) "(Howner & Hmore & Hlocals & Hrt)".
        iExists t. iFrame "Howner Hlocals Hrt". iSplit.
        * iPureIntro. by exists (Returned y),mid.
        * rewrite /Held.inputs -/Held.inputs /positional_refs big_sepL_cons big_sepL_app.
          by iFrame.
      + iDestruct "Hr" as (mid Hfirst) "((Hf & Hargs & _) & Hu)".
        iExists mid. iSplit; first by iPureIntro; exists (Raised e),mid.
        cbn [Held.status held_owner fst snd]. iFrame "Hx Hsaved Hu".
        rewrite /Held.inputs -/Held.inputs /positional_refs big_sepL_cons big_sepL_app.
        by iFrame.
  Qed.
End Caller.
