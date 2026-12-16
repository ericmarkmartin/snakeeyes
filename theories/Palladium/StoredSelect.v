From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionEval Block
  Flow FlowCompiler StatementRaise CatchDecision NestedCatch StoredBlock StoredRelease
  StoredExecution StoredForward StoredScan.

(* A plan is selected for an actual argument vector. It is not a rule
   for every future invocation of the same code object. *)
Inductive storage_plan :=
  | KeepLexical (program : routes)
  | StoreSlots (code : Suite.code).

Section Selection.
  Context `{EqDecision Name, Countable Id}.
  Variable b : local_block Name Id.
  Variable omit : list Name.
  Variable entries : Forwarding.rules (Id:=Id).
  Variable pins : list Id.
  Variable xs : list Id.
  Local Notation table := (body_pool (returning b)).
  Local Notation names := (formals (returning b)).
  Local Notation lexical := (lower_routine (Flow.from_block b) xs).
  Local Notation compact := (lower_suite table names (length xs) (store_block omit b)).
  Local Notation accepted code := (scan_drops entries table pins code xs 0).

  Definition select_storage :=
    match lexical with
    | None => None
    | Some program =>
        match compact with
        | Some code => if accepted code then Some (StoreSlots code) else Some (KeepLexical program)
        | None => Some (KeepLexical program)
        end
    end.

  Theorem selection_available : is_Some select_storage <-> is_Some lexical.
  Proof.
    unfold select_storage. destruct lexical as [program|]; last done.
    destruct compact as [code|]; last by split; intros; eexists.
    destruct (accepted code); split; intros; eexists; done.
  Qed.

  Lemma selection_cases plan :
    select_storage = Some plan ->
    match plan with
    | KeepLexical program => lexical = Some program
    | StoreSlots code => compact = Some code ∧ accepted code = true
    end.
  Proof.
    unfold select_storage. destruct lexical as [program|]; last done.
    destruct compact as [code|]; last by intros [= <-].
    destruct (accepted code) eqn:Hscan; by intros [= <-].
  Qed.

  Context {W Slot : Type}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.

  Lemma selected_slots code :
    Forwarding.runtime_fact entries (api s) ->
    select_storage = Some (StoreSlots code) ->
    compact = Some code ∧ ∀ w, block_pins api model missing policy s b omit pins xs w.
  Proof.
    intros Hvalid Hplan. apply selection_cases in Hplan as [Hlower Hscan].
    split; first done. intros w.
    apply lower_suite_valid in Hlower as (_ & Hlen & Hcheck).
    exact (proj1 (scan_covered entries table pins api model missing policy s omit
      (body_statement (returning b)) Hvalid names (initializers b) xs code 0 w Hlen Hcheck Hscan)).
  Qed.

  Variable release : release_action W Id.
  Variable boolean : Id -> option bool.

  (* The fallback needs neither the callback summary nor a silent
     release argument. A binding using slots must supply both. *)
  Definition plan_contract plan :=
    match plan with
    | KeepLexical _ => True
    | StoreSlots _ => Forwarding.runtime_fact entries (api s) ∧ silent_for pins release
    end.

  Definition plan_observation plan mode w post :=
    match plan with
    | KeepLexical program => run_routes (api s) boolean table mode program (body_inputs xs) w post
    | StoreSlots _ =>
        slot_observation mode (block_progress api s b omit xs w)
          (block_releases api s b omit release xs w) post
    end.

  Theorem selection_sound plan mode w post :
    select_storage = Some plan -> plan_contract plan ->
    (evaluate_block (api s) mode b xs w post <-> plan_observation plan mode w post).
  Proof.
    intros Hplan Hcontract. destruct plan as [program|code].
    - apply selection_cases in Hplan. rewrite -(straight_preserves _ boolean).
      exact (compile_routine (api s) boolean mode (Flow.from_block b) xs program w post Hplan).
    - destruct Hcontract as [Hvalid Hquiet].
      destruct (selected_slots code Hvalid Hplan) as [Hcheck Hpins].
      exact (block_with_releases api model missing policy s b omit release pins Hquiet
        code mode xs w post Hcheck (Hpins w)).
  Qed.
End Selection.
