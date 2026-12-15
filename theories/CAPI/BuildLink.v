From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BuildSequence BuildPlan BuildUnits.
From SnakeEyes.Iris Require Import Contract Effects Bind Publication BuildJob BuildDrain BuildGroup
  BuildMap BuildPlan BuildCall BuildLink.
From SnakeEyes.CAPI Require Import Binding ObjectCall BuildInput BuildCall BuildPlan.
Require SnakeEyes.CAPI.VaList.

(* A reader returns a tree of format tokens and typed arguments. The
   converter sees two pointers. The object's abstract identity, string
   contents and proof about the callback are not encoded in this tree. *)
Definition token := (text * list VaList.argument)%type.
Definition erase {Σ W O E} (a : input Σ W O E) : token := (spelling a,physical a).

Section Link.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable private : array_kind -> BuildSequence.cursor O -> nat -> iProp Σ.
  Variable svc : services Σ O E.
  Variable seq : array_kind -> entries Σ O E (BuildSequence.cursor O).
  Variable dict : dict_entries Σ O E.
  Local Notation result := (api_result O E).
  Local Notation tree := (plan (input Σ W O E)).
  Variable singleton : program Σ result.
  Variable to_value : binding Σ result val.
  Variable convert : token -> program Σ result.

  Definition action (a : input Σ W O E) := BuildUnits.run m id (logical a).
  Local Notation units := (convert_spec runtime hold erase convert action
    (before_unit runtime receiver owned) (after_unit receiver)).
  Local Notation core := (objects m).
  Local Notation all_services := (services_spec core (replace_error m) (arrays m)
    (dictionaries m) runtime hold raised private svc seq dict).
  Definition obligations :=
    (□ all_services ∗ □ ready runtime hold (none core singleton) ∗
     publication_spec runtime hold pointer_value owned to_value ∗ units)%I.

  Definition route {B : Type} (read : binding Σ (format_arg * B) (plan token)) :=
    dispatch (λ a, invoke read a (λ p,
      invoke (machine svc seq dict singleton convert) p (λ out, invoke to_value out finish))).

  (* An implementation can establish this by symbolic execution of
     its own body. The ABI and the stack frame stay in this premise. *)
  Definition realizes {B : Type} (read : binding Σ (format_arg * B) (plan token))
      (call : format_arg * B -> expr) :=
    (□ ∀ a Φ, run (route read) a Φ -∗ WP call a {{ Φ }})%I.

  Lemma bind {B} (source : B -> tree -> iProp Σ) read call :
    obligations -∗ read_spec fmt source (transform erase) read -∗
    realizes read call -∗
    spec runtime fmt source (before runtime receiver owned) (after receiver) (build m)
      (object_binding owned call).
  Proof.
    iIntros "(#Hsvc & #Hnone & Hpub & Hleaf) Hread #Hbody".
    iPoseProof (link core (replace_error m) (arrays m) (dictionaries m) runtime
      hold raised private svc seq dict singleton pointer_value owned to_value
      erase convert action (before_unit runtime receiver owned) (after_unit receiver)
      fmt source read with "Hread Hsvc Hnone Hpub Hleaf") as "#Hcall".
    iIntros "!>" (f v p w) "Hf Hv Hp Hw".
    iPoseProof ("Hcall" $! f v p w with "Hf Hv Hp Hw") as "H".
    iApply ("Hbody" $! (f,v)). iExact "H".
  Qed.

  Theorem direct_entry kinds read entry :
    obligations -∗ read_spec (fmt (W:=W) (O:=O) (E:=E)) (BuildCall.physical args kinds) (transform erase) read -∗
    realizes read (build_call entry) -∗ api m runtime receiver owned kinds entry.
  Proof. exact (bind (BuildCall.physical args kinds) read (build_call entry)). Qed.

  Theorem cursor_entry project read entry :
    obligations -∗ read_spec (fmt (W:=W) (O:=O) (E:=E)) (BuildCall.cursor args project) (transform erase) read -∗
    realizes read (cursor_call entry) -∗ va_api m runtime receiver owned project entry.
  Proof. exact (bind (BuildCall.cursor args project) read (cursor_call entry)). Qed.
End Link.
