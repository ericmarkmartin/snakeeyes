From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes
  ContextManager CallStack.
From SnakeEyes.Palladium Require Import Language Execution PhaseWP PrimitiveJob ManagerStack.

Section Atomic.
  Context {W A E : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).

  Lemma wp_perform_effect (op : effect W A E) w Φ :
    (∃ r u, op w r u) ->
    token (w,None) -∗ (∀ r u, ⌜op w r u⌝ -∗ token (u,pending r) ==∗ Φ r) -∗
    job_wp δ (primitive_job (perform_effect op)) Φ.
  Proof.
    iIntros ([r [u Hr]]) "Ht Hfinish".
    iApply (wp_primitive (perform_effect op) δ (w,None) with "Ht").
    { by exists r,(u,pending r). }
    iIntros (reply [v err] [_ [Hrun Herr]]) "Ht".
    cbn in Herr. subst err. by iApply ("Hfinish" $! reply v with "[//] Ht").
  Qed.
End Atomic.

(* A class entry already containing the desired callable has no
   descriptor to execute. An ordinary function descriptor would
   instead need binding evidence and can return a different identity. *)
Section Direct.
  Context {W Slot : Type} `{Countable Id}.
  Variable config : manager_services W Id Slot.
  Local Notation attrs := (special_methods config).
  Definition direct_binding which x w :=
    match class_field (graph attrs w) (ancestors attrs w) x (method_name which) with
    | Some d => Returned d
    | None => Raised (missing_error config which x w)
    end.

  Definition no_binding_needed :=
    ∀ which x w d,
      class_field (graph attrs w) (ancestors attrs w) x (method_name which) = Some d ->
      getter (descriptor attrs w d) = None.

  Context {Frame Native C K : Type}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.

  Lemma direct_binding_exact :
    no_binding_needed ->
    ∀ which x w r u, bind_method (stack_context p s config) which x w r u <->
      r = direct_binding which x w ∧ u = w.
  Proof.
    intros Hd which x w r u. unfold bind_method,direct_binding.
    cbn [methods missing_method stack_context].
    destruct (class_field _ _ _ _) as [d|] eqn:Hfield.
    - by rewrite (Hd which x w d Hfield).
    - naive_solver.
  Qed.

  Variable heap : W -> object_heap Id.
  Definition verdict_ready :=
    ∀ e obj w, live (heap w) obj ->
      (∃ answer next, exit_verdict config e obj w answer next) ∧
      ∀ answer next, exit_verdict config e obj w answer next ->
        next = w ∧ (match answer with Raised err => live (heap w) err | Returned _ => True end).
End Direct.
