From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BuildGroup BuildMap BuildPlan
  VariadicCalls StackCall.
From SnakeEyes.Iris Require Import Contract Effects Bind BuildJob BuildDrain BuildGroup BuildMap
  BuildPlan BuildLink BuildStack StackApply StackReserve StackMethod.

(* A plan's top-level count determines stack allocation. Nested groups
   compile exactly as in the ordinary builder. The top level neither
   allocates an implicit tuple nor maps empty input to Python None. *)
Section Plan.
  Context {Σ : gFunctors} {W Key Slot E R A D : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable arrays : array_kind -> sequence W Id E R.
  Variable maps : mapping W Id E.
  Variable memory : stack_memory W E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable private : array_kind -> R -> nat -> iProp Σ.
  Variable area : nat -> iProp Σ.
  Variable svc : services Σ Id E.
  Variable seq : array_kind -> entries Σ Id E R.
  Variable dict : dict_entries Σ Id E.
  Variable buf : buffers Σ E.
  Local Notation result := (api_result Id E).
  Local Notation step := (program Σ result).
  Local Notation core := (VariadicCalls.builder m).
  Variable erase : A -> D.
  Variable convert : D -> step.
  Variable effect_of : A -> effect W Id E.
  Variable before after : A -> iProp Σ.
  Local Notation unit := (leaf erase convert effect_of after).
  Local Notation group := (build core replace arrays maps svc seq dict).
  Local Notation semantic := (assemble core replace arrays maps).
  Local Notation physical := (block_code svc seq dict).
  Local Notation vector_entry := (binding Σ (list Id) result).

  Definition jobs := emit effect_of semantic.
  Definition steps := emit convert physical.
  Definition worker (vector : vector_entry) (p : plan D) :=
    stack_ops svc (complete svc vector) (steps p).
  Definition launch (vector : vector_entry) p :=
    StackReserve.start buf (count p) (worker vector p).

  Definition obligations :=
    (□ services_spec core replace arrays maps runtime hold raised private svc seq dict ∗
     convert_spec runtime hold erase convert effect_of before after ∗
     acquire_spec memory runtime area buf ∗ free_spec memory runtime area buf)%I.

  Lemma actions p : action <$> emit unit group p = jobs p.
  Proof. by rewrite (emit_map _ _ _ _ p (action_build core replace arrays maps svc seq dict)). Qed.
  Lemma operations p : code <$> emit unit group p = steps (transform erase p).
  Proof.
    by rewrite (emit_map _ _ _ _ p (code_build core replace arrays maps svc seq dict)) /steps emit_transform.
  Qed.

  Theorem process_ready f vector target p :
    obligations -∗ vector_spec m runtime hold f target vector -∗
    inputs before p -∗ target -∗
    ready runtime hold (Job (process m replace f (jobs p)) (worker vector (transform erase p))
      (outputs after p ∗ target)).
  Proof.
    iIntros "(#Hsvc & #Hleaf & _ & _) #Hvec Hin Hf".
    iPoseProof (prepare_all runtime hold erase convert effect_of before after p
      with "Hleaf Hin") as "H".
    iPoseProof (prepare_tree core replace arrays maps runtime hold raised private svc seq dict
      unit p with "Hsvc H") as "Htree".
    iPoseProof "Hsvc" as "[#Hdrop _]".
    iPoseProof (StackApply.prepare m runtime hold svc f target vector replace raised _
      with "Hdrop Hvec Htree Hf") as "H".
    iIntros (w) "Hw". iSpecialize ("H" $! w with "Hw").
    iEval (rewrite /stacked /= actions operations) in "H".
    iApply (run_effect_wand with "H"). iIntros (out final _) "[[Hr Hf] Hout]".
    iEval (rewrite returns_tree /returned big_sepL_fmap) in "Hr". by iFrame.
  Qed.

  Theorem function_ready f vector target p :
    obligations -∗ vector_spec m runtime hold f target vector -∗
    executes runtime hold (inputs before p) (outputs after p) target
      (StackCall.run m replace memory f (jobs p)) (launch vector (transform erase p)).
  Proof.
    iIntros "#H #Hvec". iPoseProof "H" as "(_ & _ & #Hget & #Hfree)".
    have Hn : count (transform erase p) = length (jobs p).
    { rewrite /jobs emitted_count. by induction p; simpl; congruence. }
    rewrite /launch Hn. iApply (with_stack m replace memory runtime hold area buf
      f (jobs p) _ _ _ _ with "Hget Hfree []").
    iIntros "!> Hin Hf". by iApply (process_ready with "H Hvec Hin Hf").
  Qed.

  Theorem method_ready x name target lookup check (vector : Id -> vector_entry) p :
    obligations -∗ lookup_spec m runtime hold target x name lookup -∗
    check_spec m runtime hold check -∗
    (□ ∀ f, vector_spec m runtime hold f (hold f) (vector f)) -∗
    executes runtime hold (inputs before p) (outputs after p) target
      (call m replace memory x (Some name) (jobs p))
      (method svc (λ f, launch (vector f) (transform erase p)) check lookup).
  Proof.
    iIntros "#H #Hlookup #Hcheck #Hvec".
    iPoseProof "H" as "(((_ & _ & _ & #Hdrop) & _ & _) & _)".
    iApply (StackMethod.method_ready m runtime hold svc _ _
      (λ f, StackCall.run m replace memory f (jobs p))
      (λ f, launch (vector f) (transform erase p)) check target x name lookup
      with "Hdrop Hlookup Hcheck []").
    iIntros "!>" (f). by iApply (function_ready with "H Hvec").
  Qed.
End Plan.
