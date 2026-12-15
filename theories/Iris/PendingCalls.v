From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result PendingCalls.
From SnakeEyes.Iris Require Import Contract.

Section Pending.
  Context {Σ : gFunctors} {W F A Internal E V : Type}.
  Variable model : pending_model W F A Internal E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ready : iProp Σ.
  Variable accepted completed : F -> A -> iProp Σ.
  Variable encode : V -> bool -> Prop.
  Variable execute : binding Σ (F * A) (api_result unit E).
  Implicit Types (f : F) (a : A) (P : iProp Σ) (w : W).

  Definition pending_callback f a P : iProp Σ :=
    (∀ w, ⌜callback_ready model w⌝ -∗ P -∗ runtime w None -∗
      run execute (f,a) (λ out, ∃ after, ⌜invoke_pending (public_queue model) (f,a) w out after⌝ ∗
        completed f a ∗ runtime after (pending_error out)))%I.

  Definition pending_job (call : F * A) : iProp Σ :=
    (∃ P, pending_callback call.1 call.2 P ∗ P)%I.

  Lemma invoke_job f a w :
    callback_ready model w -> pending_job (f,a) -∗ runtime w None -∗
    run execute (f,a) (λ out, ∃ after, ⌜invoke_pending (public_queue model) (f,a) w out after⌝ ∗
      completed f a ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hready) "H Hw". iDestruct "H" as (P) "[Hcallback HP]".
    iApply ("Hcallback" with "[//] HP Hw").
  Qed.

  (* A producer can be detached. A rejected request returns its
     one-shot obligation and payload without installing an exception. *)
  Definition offer_post f a P v : iProp Σ :=
    (ready ∗ ∃ ok, ⌜encode v ok⌝ ∗ if ok then accepted f a else pending_callback f a P ∗ P)%I.

  Definition add_spec (entry : binding Σ (F * A) V) : iProp Σ :=
    (□ ∀ f a P, ready -∗ pending_callback f a P -∗ P -∗ run entry (f,a) (offer_post f a P))%I.

  Definition make_post w (out : api_result unit E) : iProp Σ :=
    (∃ after, ⌜make_pending model w out after⌝ ∗ ⌜attached model after⌝ ∗
      runtime after (pending_error out))%I.

  Definition make_spec (entry : binding Σ unit (api_result unit E)) : iProp Σ :=
    (□ ∀ w, ⌜attached model w⌝ -∗ runtime w None -∗ run entry tt (make_post w))%I.

  Lemma make_other_thread entry w :
    attached model w -> main_thread model w = false ->
    make_spec entry -∗ runtime w None -∗
    run entry tt (λ out, ⌜out = Returned tt⌝ ∗ runtime w None)%I.
  Proof.
    iIntros (Hattached Hother) "#Hmake Hw".
    iApply (run_wand with "(Hmake [//] Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[_ Hw]".
    destruct (off_main _ _ _ _ Hother Hstep) as [-> ->]. iSplit; done.
  Qed.

  Lemma submit_make_calls add make f a P w :
    attached model w ->
    add_spec add -∗ make_spec make -∗ ready -∗ pending_callback f a P -∗ P -∗ runtime w None -∗
    run add (f,a) (λ v, ready ∗ ∃ ok, ⌜encode v ok⌝ ∗
      if ok then accepted f a ∗ run make tt (make_post w)
      else pending_callback f a P ∗ P ∗ runtime w None)%I.
  Proof.
    iIntros (Hattached) "#Hadd #Hmake Hready Hcb HP Hw".
    iApply (run_wand with "(Hadd Hready Hcb HP)"). iIntros (v) "[$ H]".
    iDestruct "H" as (ok Hv) "H". iExists ok. iSplit; first done.
    destruct ok; last by iDestruct "H" as "[$ $]".
    iFrame "H". iApply ("Hmake" with "[//] Hw").
  Qed.
End Pending.
