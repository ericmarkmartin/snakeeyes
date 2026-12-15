From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text BuildValue BuildPlan BuildUnits.
From SnakeEyes.CAPI Require Import Unary Reference CString BuildInput BuildCall.
Require SnakeEyes.Runtime.BuildScalar SnakeEyes.Runtime.BuildStrings.
Require SnakeEyes.CAPI.VaList SnakeEyes.CAPI.Vararg SnakeEyes.CAPI.BuildConverter
  SnakeEyes.CAPI.BuildScalar SnakeEyes.CAPI.BuildStrings.
Local Open Scope list_scope.

Inductive input (Σ : gFunctors) (W O E : Type) :=
  | Object (tag : BuildConverter.tag) (address : loc) (obj : option O)
  | Number (form : Runtime.BuildScalar.form) (n : Z)
  | StringArg (address : loc) (value : Runtime.BuildStrings.input)
  | Convert (tag : BuildConverter.tag) (fn context : loc) (body : effect W O E)
      (returned : iProp Σ).
Arguments Object {Σ W O E} _ _ _.
Arguments Number {Σ W O E} _ _.
Arguments StringArg {Σ W O E} _ _.
Arguments Convert {Σ W O E} _ _ _ _ _.

Definition mode tag :=
  match tag with BuildConverter.NCode => Transfer | _ => Retain end.
Definition plain tag : text :=
  [match tag with
   | BuildConverter.OCode => 79 | BuildConverter.SCode => 83 | BuildConverter.NCode => 78
   end].

Section Units.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation arg := (input Σ W O E).
  Local Notation tree := (plan arg).

  Definition spelling (a : arg) :=
    match a with
    | Object t _ _ => plain t
    | Number form _ => Runtime.BuildScalar.spelling form
    | StringArg _ data => Runtime.BuildStrings.spelling data
    | Convert t _ _ _ _ => BuildConverter.spelling t
    end.

  Definition physical (a : arg) :=
    match a with
    | Object _ p _ => [VaList.Ptr VaList.Object p]
    | Number form n => [BuildScalar.actual form n]
    | StringArg p data => BuildStrings.args p data
    | Convert _ k d _ _ => BuildConverter.args k d
    end.

  Definition logical (a : arg) : item O (effect W O E) :=
    match a with
    | Object t _ value => Reference (mode t) value
    | Number form n => Scalar form n
    | StringArg _ data => StringInput data
    | Convert _ _ _ body _ => Callback body
    end.

  (* An ampersand job can mutate its context. It is callable in the
     world left by previous jobs, even when running during cleanup. *)
  Definition converter k d (body : effect W O E) (back : iProp Σ) :=
    (∀ w, runtime w None -∗
      WP call_ptr k d {{ v, back ∗ object_post runtime owned (body w) v }})%I.

  Definition before_unit (a : arg) : iProp Σ :=
    match a with
    | Object t p value =>
        live_argument (match mode t with Retain => receiver | Transfer => owned end) p value
    | Number _ _ => emp%I
    | StringArg p data => BuildStrings.storage p data
    | Convert _ k d body back => converter k d body back
    end.
  Definition after_unit (a : arg) : iProp Σ :=
    match a with
    | Object t p value =>
        match mode t with Retain => live_argument receiver p value | Transfer => emp%I end
    | Number _ _ => emp%I
    | StringArg p data => BuildStrings.storage p data
    | Convert _ _ _ _ back => back
    end.

  Definition args (p : tree) := flat_map physical (leaves p).
  Definition shape (p : tree) := Vararg.classify <$> args p.
  Definition fmt (f : format_arg) (p : tree) :=
    (⌜character_count (render spelling p) ≤ max_int i32⌝ ∗
     cstring_fraction f.1 f.2 (render spelling p))%I.
  Definition before (p : tree) := ([∗ list] a ∈ leaves p, before_unit a)%I.
  Definition after (p : tree) := ([∗ list] a ∈ leaves p, after_unit a)%I.
  Definition build := execute m id logical.

  Definition api := BuildCall.direct runtime owned fmt args before after build.
  Definition va_api := BuildCall.via_copy runtime owned fmt args before after build.

  Lemma wp_build kinds entry f vs p w :
    shape p = kinds -> Forall2 Vararg.denotes vs (args p) ->
    api kinds entry -∗ fmt f p -∗ before p -∗ runtime w None -∗
    WP build_call entry (f,vs) {{ v, fmt f p ∗ after p ∗ object_post runtime owned (build p w) v }}.
  Proof. exact (BuildCall.wp_direct runtime owned fmt args before after build kinds entry f vs p w). Qed.

  Lemma wp_copy project entry f cursor p w :
    va_api project entry -∗ fmt f p -∗ VaList.active project cursor (args p) -∗
    before p -∗ runtime w None -∗
    WP cursor_call entry (f,cursor) {{ v, fmt f p ∗ VaList.active project cursor (args p) ∗
      after p ∗ object_post runtime owned (build p w) v }}.
  Proof.
    exact (BuildCall.wp_copy runtime owned fmt args before after build project entry f cursor p w).
  Qed.
End Units.
