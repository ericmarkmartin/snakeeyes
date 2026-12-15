From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI NativeThreads.
From SnakeEyes.Iris Require Import Contract Reference.

Section Threads.
  Context {Σ : gFunctors} {W I V : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : native_threads W Native I.
  Variable state : W -> iProp Σ.
  Variable identifier size_value status_value : V -> Z -> Prop.
  Implicit Types (t : T) (i : I) (w : W) (size : Z) (v : V).

  (* Both ID queries can initialize the native thread library, including
     from a detached worker. The binding relates worker to its caller. *)
  Definition initialized_post w : iProp Σ :=
    (∃ after, ⌜init_step model worker ops w after⌝ ∗ state after)%I.

  Definition init_spec (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ w, ⌜on_worker model worker w⌝ -∗ state w -∗ run entry tt (λ _, initialized_post w))%I.

  Definition identity_spec kind (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w, ⌜on_worker model worker w⌝ -∗ state w -∗
      run entry tt (λ v, ⌜identifier v (identity ops worker kind)⌝ ∗ initialized_post w))%I.

  Lemma initialized_identity init get kind w :
    on_worker model worker w ->
    init_spec init -∗ identity_spec kind get -∗ state w -∗
    run init tt (λ _, run get tt (λ v, ⌜identifier v (identity ops worker kind)⌝ ∗
      initialized_post w))%I.
  Proof.
    iIntros (Hactive) "#Hinit #Hget Hw".
    iApply (run_wand with "(Hinit [//] Hw)"). iIntros (u) "H".
    iDestruct "H" as (mid Hfirst) "Hw". have Hworker := proj1 Hfirst.
    iApply (run_wand with "(Hget [//] Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (after Hsecond) "Hw".
    have -> := init_idempotent _ _ _ _ _ _ Hfirst Hsecond. iExists mid. by iFrame.
  Qed.

  Definition stack_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ t i w, ⌜attached_thread model worker t i w⌝ -∗ state w -∗
      run entry tt (λ v, ⌜size_value v (stack_setting ops w i)⌝ ∗ state w))%I.

  Definition set_stack_spec (entry : binding Σ V V) : iProp Σ :=
    (□ ∀ v size t i w, ⌜size_value v size⌝ -∗ ⌜attached_thread model worker t i w⌝ -∗ state w -∗
      run entry v (λ r, ∃ status after, ⌜set_stack_step model worker ops t i w size status after⌝ ∗
        ⌜status_value r (stack_code status)⌝ ∗ state after))%I.

  Definition configured t i w size v : iProp Σ :=
    (∃ status after, ⌜set_stack_step model worker ops t i w size status after⌝ ∗
      ⌜size_value v (configured_size ops i w size status)⌝ ∗ state after)%I.

  Lemma configure_calls set get v size t i w :
    size_value v size -> attached_thread model worker t i w ->
    set_stack_spec set -∗ stack_spec get -∗ state w -∗
    run set v (λ _, run get tt (configured t i w size)).
  Proof.
    iIntros (Hsize Hcurrent) "#Hset #Hget Hw".
    iApply (run_wand with "(Hset [//] [//] Hw)"). iIntros (r) "H".
    iDestruct "H" as (status after Hstep) "[_ Hw]".
    have Hafter := proj1 (proj2 Hstep).
    iApply (run_wand with "(Hget [//] Hw)"). iIntros (z) "[%Hvalue Hw]".
    iExists status, after. rewrite -(read_configuration _ _ _ _ _ _ _ _ _ Hstep). by iFrame.
  Qed.

  Lemma small_setting_unchanged t i w size v :
    custom_stacks ops = true -> (0 < size < 32768)%Z ->
    configured t i w size v -∗ ⌜size_value v (stack_setting ops w i)⌝ ∗ state w.
  Proof.
    iIntros (Hsupported Hsmall) "H". iDestruct "H" as (status after Hstep) "[%Hvalue Hw]".
    destruct (stack_too_small _ _ _ _ _ _ _ _ _ Hsupported Hsmall Hstep) as [-> ->]. by iFrame.
  Qed.
End Threads.

Section Information.
  Context {Σ : gFunctors} {W I V O P E : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable info : info_model W I O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option P -> Prop.
  Variable owned : P -> O -> iProp Σ.

  Definition info_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ t i w, ⌜attached_thread model worker t i w⌝ -∗
      ⌜can_initialize_info info i w⌝ -∗ runtime w None -∗
      run entry tt (owned_post runtime denotes owned (info_call info i w)))%I.
End Information.
