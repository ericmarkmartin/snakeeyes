From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed BuildValue BuildGroup BuildMap BuildPlan Audit AuditPlan.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob BuildDrain BuildGroup BuildMap
  BuildPlan BuildCall BuildLink AuditPrepare AuditPlan.

(* An audit call bypasses the None convention for empty formats.
   The empty tuple service doubles as unreachable code in the generic
   builder. In particular the worker requires no None allocation rule. *)
Section Link.
  Context {Σ : gFunctors} {W O C E R A D : Type}.
  Variable audit : audit_model W O C E.
  Variable pack : list O -> effect W O E.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable arrays : array_kind -> sequence W O E R.
  Variable maps : mapping W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable private : array_kind -> R -> nat -> iProp Σ.
  Variable svc : services Σ O E.
  Variable seq : array_kind -> entries Σ O E R.
  Variable dict : dict_entries Σ O E.
  Local Notation result := (api_result O E).
  Variable test : binding Σ O bool.
  Variable singleton : binding Σ O result.
  Variable drop : binding Σ O unit.
  Variable empty : program Σ result.
  Variable erase : A -> D.
  Variable convert : D -> program Σ result.
  Variable effect_of : A -> effect W O E.
  Variable before after : A -> iProp Σ.

  Local Notation description := (leaf erase convert effect_of after).
  Local Notation service := (services_spec m replace arrays maps runtime hold raised private svc seq dict).
  Local Notation build := (evaluate m replace arrays maps effect_of).
  Local Notation conversion := (convert_spec runtime hold erase convert effect_of before after).
  Local Notation reader := (machine svc seq dict empty convert).
  Local Notation body p := (Bind.invoke reader p finish).
  Definition make (p : plan D) :=
    prepare_code test singleton drop empty (nonempty p) (body p).

  Lemma nonempty_job p :
    nonempty p = true -> □ service -∗ conversion -∗ inputs before p -∗
    ready runtime hold (Job (build p) (body (transform erase p)) (outputs after p)).
  Proof.
    iIntros (Hne) "#Hsvc #Hconv Hin".
    iPoseProof (prepare_all runtime hold erase convert effect_of before after p
      with "Hconv Hin") as "Hjobs".
    iPoseProof (prepare_if_empty m replace arrays maps runtime hold raised private svc seq dict
      empty description p with "Hsvc [] Hjobs") as "H".
    { iIntros (He). by subst p. }
    have He := erase_plan m replace arrays maps svc seq dict empty description
      erase convert p (λ _, eq_refl).
    iIntros (w) "Hw". iSpecialize ("H" with "Hw").
    iEval (rewrite /run_effect He semantics) in "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (final Hrun) "[[Hback Hout] Hw]".
    iEval (rewrite BuildPlan.resources /returned big_sepL_fmap) in "Hback".
    iExists final. by iFrame.
  Qed.

  Theorem worker :
    □ service -∗ conversion -∗
    □ AuditPrepare.spec audit pack runtime hold test singleton drop empty -∗
    AuditPlan.make_spec audit pack runtime (inputs before) (outputs after) build hold
      (transform erase) make.
  Proof.
    iIntros "#Hsvc #Hconv #Hwrap !>" (p) "Hin".
    rewrite /make nonempty_transform. destruct (nonempty p) eqn:Hne.
    - iPoseProof (nonempty_job p Hne with "Hsvc Hconv Hin") as "H".
      by iApply (wrap_job audit pack runtime hold test singleton drop empty _ with "Hwrap H").
    - by iApply (no_arguments audit pack runtime hold test singleton drop empty with "Hwrap Hin").
  Qed.
End Link.
