From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes
  ContextManager Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference RootList Methods
  Size Interop ExceptionStack ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  StackWP HandlerAssets Phases PhaseWP PrimitiveJob ManagerControl ManagerStack.
From SnakeEyes.Palladium Require Import ManagerAssets.

Section Jobs.
  Context {W Slot Frame Native C K : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable block : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation model := (stack_context p s config).
  Local Notation jobs := (manager_calls p s config block).
  Local Notation body := (stack_block p s block).
  Local Notation hold := (root γ).
  Local Notation managed := (managed_runtime γ η δ heap extra).
  Local Notation ticket := (frame_ticket η).
  Local Notation core := (graph_runtime heap γ id (λ w _, extra w)).
  Local Notation shared := (physical δ core).
  Local Notation linked t := (call_spec (stack_semantics (p t)) shared hold (stack_call (p t) δ)).

  Lemma stack_discard :
    ⊢ discard_spec model (managed s) hold (job_binding δ (release_job jobs)).
  Proof.
    iIntros "!>" (x err w) "Hx [(Ht & Hg & Hextra) Hs]".
    iApply (wp_primitive (λ σ (_ : unit) τ, τ = σ) δ (w,err) with "Ht").
    { by exists tt,(w,err). }
    iIntros ([] τ ->) "Ht".
    iMod (graph_release with "Hg Hx") as "Hg". iModIntro. iExists w. iFrame. done.
  Qed.

  Lemma stack_restore :
    ⊢ scoped_finish_spec (A:=Id) model managed ticket hold s
      (job_binding δ (restore_job jobs)).
  Proof.
    iIntros "!>" (saved e v w) "Hsaved Hticket [(Ht & Hg & Hextra) Hs]".
    iApply (wp_primitive (do_restore e v) δ (w,pending v) with "Ht").
    { by exists tt,(w,pending (@resolve_exception Id Id e v)). }
    iIntros ([] τ [_ ->]) "Ht".
    iMod (restore_exit γ η _ s e v with "Hg Hs Hticket") as "[Hg Hs]".
    iMod (graph_release with "Hg Hsaved") as "Hg". iModIntro. iExists w. iFrame. done.
  Qed.
End Jobs.
