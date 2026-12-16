From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Text Interop Evaluation
  VectorArguments CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership RootList Collection
  GraphBootstrap Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  StackWP StackRuns GraphDispatch ParameterPlan ParameterCall ParameterOwnership.

Definition parameter_inputs {Id} (q : call_packet Id) :=
  let p := packet_args q in
  vector_keys (arguments p) ++ parameter_values p.

(* This is the entry point after operand evaluation. Invalid arguments
   run the reporting code directly, bypassing dispatch to the body. *)
Definition start_packet {Id C K} (error : call_packet Id -> control Id Id C K)
    (q : call_packet Id) :=
  match packet_plan q with
  | Some (xs,_) => Dispatching (packet_function q) xs []
  | None => error q
  end.

Section Stack.
  Context {W Frame Native C K : Type} `{Countable Id}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable tm : text_model W Id Id.
  Variable declaration : W -> Id -> parameter_layout -> list Id -> Prop.
  Variable report : call_packet Id -> W -> Id -> W -> Prop.
  Variable error : call_packet Id -> control Id Id C K.
  Local Notation good := (packet_valid tm declaration).
  Local Notation stack := (stack_sequence p).
  Local Notation op := (parameter_call report m).

  Lemma packet_execution :
    (∀ f xs w out u, call (stack_semantics p) f xs w out u <-> call m f xs w out u) ->
    (∀ q, packet_plan q = None ->
      ∀ w out u, stack_terminates p (error q) (w,None) out u <-> reject (report q) w out u) ->
    ∀ q w out u, stack_terminates p (start_packet error q) (w,None) out u <-> op q w out u.
  Proof.
    intros Hcall Herror q w out u. rewrite /start_packet.
    destruct (packet_plan q) as [[xs rest]|] eqn:Hplan.
    - by rewrite call_termination Hcall (parameter_accepted report m _ _ _ Hplan).
    - by rewrite (Herror q Hplan) (parameter_rejected report m _ Hplan).
  Qed.

  Section Proof.
    Context `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
    Variable δ : gname.
    Variable runtime : W -> option Id -> iProp Σ.
    Variable hold : Id -> iProp Σ.
    Local Notation shared := (physical δ runtime).

    Definition report_entry : binding Σ (call_packet Id) Id.
    Proof.
      refine {| run := λ q Φ, stack_wp p δ (error q)
        (λ out, match out with Returned _ => False%I | Raised e => Φ e end) |}.
      iIntros (q Φ Ψ) "H Hk". iApply (sequential_wand stack δ with "H").
      iIntros ([x|e]) "He"; first done. by iApply "Hk".
    Defined.

    Lemma packet_inputs q :
      packet_loans hold q ⊣⊢ hold (packet_function q) ∗ positional_refs hold (parameter_inputs q).
    Proof. by rewrite /packet_loans /parameter_inputs /positional_refs big_sepL_app. Qed.

    Theorem wp_packet q w :
      good w q ->
      call_spec m shared hold (stack_call p δ) -∗
      report_spec shared hold tm declaration report report_entry -∗
      packet_loans hold q -∗ shared w None -∗
      stack_wp p δ (start_packet error q)
        (λ r, ∃ u, ⌜op q w r u⌝ ∗ (packet_loans hold q ∗ success_refs hold r) ∗
          shared u (pending r))%I.
    Proof.
      iIntros (Hgood) "#Hcall #Herr Hq Hw".
      iPoseProof (implement_parameters shared hold tm declaration report m
        report_entry (stack_call p δ) with "Herr Hcall") as "#Hspec".
      iPoseProof ("Hspec" $! q w with "[//] Hq Hw") as "H".
      iEval (rewrite /run_effect /parameter_binding /chain_binding /prepare_binding /=) in "H".
      rewrite /start_packet. destruct (packet_plan q) as [[xs spare]|].
      - iApply ("H" $! []). iIntros (out) "Hr".
        iDestruct "Hr" as (after Hrun) "(Hrefs & Ht & Hu)".
        iApply (wp_finish p δ after with "Ht"). iIntros "Ht". iExists after. by iFrame.
      - iApply (sequential_wand stack δ with "H"). by iIntros ([x|e]) "H".
    Qed.
  End Proof.

  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Local Notation shared γ δ := (physical δ (graph_runtime heap γ id (extra γ))).

  Theorem graph_parameter_safe q w reserve :
    good w q -> heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ packet_function q :: parameter_inputs q) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ `{!invGS Σ} γ δ, ⊢ call_spec m (shared γ δ) (root γ) (stack_call p δ)) ->
    (∀ `{!invGS Σ} γ δ, ⊢ report_spec (shared γ δ) (root γ) tm declaration report
      (report_entry δ)) ->
    adequate (Λ:=stack_language p) NotStuck (start_packet error q) (w,None)
      (λ r σ, σ.2 = pending r ∧
        dispatch_exit_facts (op q) heap (packet_function q) (parameter_inputs q) w r σ.1).
  Proof.
    intros Hgood Hclosed Hlive Hinit Hlinked Hreport.
    apply (graph_dispatch_safe stack _ (op q) heap _ _ _ Σ extra reserve Hclosed Hlive Hinit).
    iIntros (Hinv γ δ) "Hf Hargs Hw".
    iApply (sequential_wand stack δ with "[-]").
    - iApply (wp_packet δ _ _ q w Hgood with "[] [] [Hf Hargs] Hw").
      + by iApply Hlinked.
      + by iApply Hreport.
      + rewrite packet_inputs. by iFrame.
    - iIntros (out) "H". iDestruct "H" as (after Hrun) "((Hq & Hr) & Hu)".
      iEval (rewrite packet_inputs) in "Hq". iDestruct "Hq" as "[Hf Hargs]".
      iExists after. by iFrame.
  Qed.
End Stack.
