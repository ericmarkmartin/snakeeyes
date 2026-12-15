From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BuildSequence BuildPlan BuildUnits StackPlan.
From SnakeEyes.Iris Require Import Contract Bind Publication Adoption BuildJob BuildDrain BuildGroup
  BuildMap BuildPlan StackReserve StackApply StackMethod StackPlan StackCall.
From SnakeEyes.CAPI Require Import Reference Binding BuildValue BuildInput BuildPlan BuildLink
  BuildDispatch BuildReader VariadicCalls StackCall.
Require SnakeEyes.CAPI.Vararg.

Section Link.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : Runtime.StackPlan.model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation result := (api_result Id E).
  Local Notation task := (program Σ result).
  Local Notation hold := (held pointer_value owned).
  Local Notation live := (BuildValue.live receiver).
  Local Notation u := (units m).
  Local Notation vm := (variadic m).
  Local Notation replace := (replace_error u).
  Local Notation pre := (before runtime receiver owned).
  Local Notation post := (after receiver).
  Local Notation effect_of := (BuildLink.action u).
  Local Notation jobs := (Runtime.StackPlan.jobs m effect_of).
  Local Notation publish := (hand_out (E:=E) pointer_value owned).
  Local Notation work S := (loc -> S -> plan token -> task).
  Local Notation reader ks := (BuildReader.direct ks).

  (* Remaining C proof obligation for the entry body. The reader and
     worker have no access to the client's logical argument descriptions. *)
  Definition realizes {S} (prefix : loc -> S -> list val) kinds entry (worker : work S) :=
    (□ ∀ a Φ, run (StackCall.route (reader kinds) worker publish) a Φ -∗
      WP call prefix entry a {{ Φ }})%I.

  Lemma bind {S} prefix name kinds entry (worker : work S) :
    worker_spec vm replace (memory m) runtime live name pre post jobs hold (transform erase) worker -∗
    realizes prefix kinds entry worker -∗ api m runtime receiver owned prefix name kinds entry.
  Proof.
    iIntros "#Hspec #Hbody".
    iPoseProof (StackCall.link vm replace (memory m) runtime live name fmt
      (BuildCall.physical args kinds) pre post jobs hold pointer_value owned (transform erase)
      (reader kinds) worker publish with "[] Hspec []") as "#Hapi".
    - iApply read_direct.
    - iApply (export_result runtime pointer_value owned (val_of_loc NULL_loc)).
      by rewrite /pointer_value val_to_of_loc.
    - iIntros "!>" (h s f v x key p w) "Hx Hs Hf Hv Hp Hw".
      iApply ("Hbody" $! (h,s,f,v)). by iApply ("Hapi" with "Hx Hs Hf Hv Hp Hw").
  Qed.

  Variable raised : E -> iProp Σ.
  Variable private : array_kind -> BuildSequence.cursor Id -> nat -> iProp Σ.
  Variable area : nat -> iProp Σ.
  Variable svc : services Σ Id E.
  Variable seq : array_kind -> entries Σ Id E (BuildSequence.cursor Id).
  Variable dict : dict_entries Σ Id E.
  Variable buf : buffers Σ E.
  Variable newref : loc.
  Variable report_null : task.
  Variable make : binding Σ token val.
  Local Notation convert := (step runtime owned newref report_null make).
  Local Notation launch := (StackPlan.launch svc seq dict buf convert).
  Local Notation check_call := (vector_spec vm runtime hold).
  Local Notation vector := (binding Σ (list Id) result).
  Local Notation prepared := (StackPlan.obligations vm replace (arrays u) (dictionaries u)
    (memory m) runtime hold raised private area svc seq dict buf erase convert effect_of
    (before_unit runtime receiver owned) (after_unit receiver)).

  Definition services_ready :=
    (□ services_spec (objects u) replace (arrays u) (dictionaries u) runtime hold raised
       private svc seq dict ∗
     acquire_spec (memory m) runtime area buf ∗ free_spec (memory m) runtime area buf ∗
     newref_spec runtime receiver owned newref ∗ null_spec u runtime owned report_null ∗
     make_spec u runtime owned make)%I.

  Theorem prepare : services_ready -∗ prepared.
  Proof.
    iIntros "(Hsvc & Hget & Hfree & Hnew & Hnull & Hmake)".
    iFrame. by iApply (dispatch_spec with "Hnew Hnull Hmake").
  Qed.

  Definition function_worker (direct : loc -> vector) : work unit :=
    λ h _, launch (direct h).

  Theorem direct_api kinds entry direct :
    services_ready -∗
    (□ ∀ h x, check_call x (live h x ∗ unnamed tt None) (direct h)) -∗
    realizes function_args kinds entry (function_worker direct) -∗
    function_api m runtime receiver owned kinds entry.
  Proof.
    iIntros "Hsvc #Hvec Hbody". iPoseProof (prepare with "Hsvc") as "#H".
    iApply (bind with "[] Hbody"). iIntros "!>" (h [] x [key|] p).
    - iIntros "!>" (w) "_ [_ %Hbad]". done.
    - iApply (function_ready vm replace (arrays u) (dictionaries u) (memory m)
        runtime hold raised private area svc seq dict buf erase convert effect_of
        (before_unit runtime receiver owned) (after_unit receiver)
        x (direct h) _ p with "H"). iApply "Hvec".
  Qed.

  Variable lookup : loc -> format_arg -> task.
  Variable check : binding Σ Id (api_result unit E).
  Variable selected : Id -> vector.
  Definition method_worker : work format_arg :=
    λ h s p, method svc (λ f, launch (selected f) p) check (lookup h s).

  Theorem method_api kinds entry :
    services_ready -∗
    (□ ∀ h s x key, lookup_spec vm runtime hold (live h x ∗ named_input s (Some key))
      x key (lookup h s)) -∗ check_spec vm runtime hold check -∗
    (□ ∀ f, check_call f (hold f) (selected f)) -∗
    realizes method_args kinds entry method_worker -∗
    StackCall.method_api m runtime receiver owned kinds entry.
  Proof.
    iIntros "Hsvc #Hget #Hcheck #Hvec Hbody". iPoseProof (prepare with "Hsvc") as "#H".
    iApply (bind with "[] Hbody"). iIntros "!>" (h s x [key|] p).
    - iApply (StackPlan.method_ready vm replace (arrays u) (dictionaries u) (memory m)
        runtime hold raised private area svc seq dict buf erase convert effect_of
        (before_unit runtime receiver owned) (after_unit receiver)
        x key _ (lookup h s) check selected p with "H [] Hcheck Hvec"). iApply "Hget".
    - iIntros "!>" (w) "_ [_ Hname]". iDestruct "Hname" as (key Hbad) "_". done.
  Qed.
End Link.
