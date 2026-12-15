From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed TuplePack BuildValue BuildSequence
  BuildPlan BuildUnits Audit AuditPlan.
From SnakeEyes.Iris Require Import Contract Bind Adoption BuildJob BuildDrain BuildGroup
  BuildMap BuildPlan BuildCall AuditPrepare AuditPhase AuditPlan AuditLink.
From SnakeEyes.CAPI Require Import Binding Status Reference AsciiConversion BuildInput BuildCall
  BuildPlan BuildLink BuildDispatch BuildReader AuditPlan.
Require SnakeEyes.CAPI.Vararg.

Section Link.
  Context {W O C E V : Type} `{!refinedcG Σ}.
  Variable audit : audit_model W O C E.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable private : array_kind -> BuildSequence.cursor O -> nat -> iProp Σ.
  Variable svc : services Σ O E.
  Variable seq : array_kind -> entries Σ O E (BuildSequence.cursor O).
  Variable dict : dict_entries Σ O E.
  Local Notation result := (api_result O E).
  Local Notation status := (api_result unit E).
  Local Notation task := (program Σ result).
  Local Notation hold := (held pointer_value owned).
  Local Notation pack := (TuplePack.pack (tuples (objects m))).
  Variable newref : loc.
  Variable report_null : task.
  Variable assemble : binding Σ token val.
  Variable test : binding Σ O bool.
  Variable singleton : binding Σ O result.
  Variable drop : binding Σ O unit.
  Variable empty : task.
  Variable saved_ref : option E -> V -> iProp Σ.
  Variable displace : option E -> E -> W -> W -> Prop.
  Variable check : program Σ (option bool).
  Variable take : program Σ V.
  Variable restore discard : binding Σ V unit.
  Variable send : loc -> bool -> binding Σ O status.
  Local Notation convert := (step runtime owned newref report_null assemble).
  Local Notation build_args := (AuditLink.make svc seq dict test singleton drop empty convert).
  Local Notation op := (build m).
  Local Notation pre := (before runtime receiver owned).
  Local Notation post := (after receiver).
  Local Notation route := (λ s : format_arg, send s.1).
  Variable kinds : list Vararg.kind.

  Definition services_ready :=
    (□ services_spec (objects m) (replace_error m) (arrays m) (dictionaries m)
      runtime hold raised private svc seq dict ∗
     newref_spec runtime receiver owned newref ∗ null_spec m runtime owned report_null ∗
     BuildDispatch.make_spec m runtime owned assemble ∗
     □ AuditPrepare.spec audit pack runtime hold test singleton drop empty ∗
     □ ∀ s event, AuditPhase.spec audit runtime hold saved_ref displace check take restore
        discard (route s) drop event (name s event))%I.

  Definition worker := AuditPlan.implement (BuildReader.direct kinds) build_args
    check take restore discard route drop.

  (* The C implementation has to simulate the worker, including integer
     return encoding. Converter effects are never inputs to its code. *)
  Definition realizes entry :=
    (□ ∀ a Φ, run worker a Φ -∗
       run (int_binding status_code (AuditPlan.call entry)) a Φ)%I.

  Lemma reader :
    ⊢ read_spec (format (W:=W) (O:=O) (E:=E)) (BuildCall.physical args kinds)
      (transform erase) (BuildReader.direct kinds).
  Proof.
    iPoseProof (read_direct (W:=W) (O:=O) (E:=E) kinds) as "#H".
    iIntros "!>" (f vs p) "[%Hok Hf] Hv".
    iApply (run_wand with "(H Hf Hv)"). iIntros (y) "[$ [$ $]]". done.
  Qed.

  Theorem direct_api entry :
    services_ready -∗ realizes entry -∗ api audit m runtime receiver owned kinds entry.
  Proof.
    iIntros "(#Hsvc & #Hnew & #Hnull & #Hbuild & #Htuple & #Hphase) #Hbody".
    iPoseProof (dispatch_spec m runtime receiver owned newref report_null assemble
      with "Hnew Hnull Hbuild") as "#Hconv".
    iPoseProof (AuditLink.worker audit pack (objects m) (replace_error m) (arrays m)
      (dictionaries m) runtime hold raised private svc seq dict test singleton drop empty
      erase convert (BuildLink.action m) (before_unit runtime receiver owned) (after_unit receiver)
      with "Hsvc Hconv Htuple") as "#Hmake".
    iPoseProof (AuditPlan.link audit pack runtime name format (BuildCall.physical args kinds)
      pre post op hold (transform erase) (BuildReader.direct kinds) build_args saved_ref
      displace check take restore discard route drop with "Hphase [] Hmake") as "#Hapi".
    { iApply reader. }
    iIntros "!>" (s f vs event p saved w) "Hs Hf Hv Hin Hw".
    iApply ("Hbody" $! (s,f,vs)). by iApply ("Hapi" with "Hs Hf Hv Hin Hw").
  Qed.
End Link.
