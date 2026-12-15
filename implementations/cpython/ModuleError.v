From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result TypeInfo.
From SnakeEyes.CAPI Require Import CString Stack.
From SnakeEyes.CPython Require Import Fields TypeName BufferRequest TypeModuleCode.

Local Open Scope string_scope.

Record module_errors := ModuleErrors {
  module_type_error : loc;
  module_report : loc;
  module_static : loc;
  module_missing : loc;
  module_unmatched : loc
}.

Inductive module_diagnostic := StaticClass | MissingModule | UnmatchedDefinition.

Definition module_reason why :=
  match why with
  | StaticClass => StaticType
  | MissingModule => NoModule
  | UnmatchedDefinition => NoMatchingDefinition
  end.

Definition module_message why :=
  abstract_bytes (match why with
  | StaticClass => "PyType_GetModule: Type '%s' is not a heap type"
  | MissingModule => "PyType_GetModule: Type '%s' has no associated module"
  | UnmatchedDefinition => "PyType_GetModuleByDef: No superclass of '%s' has the given module"
  end).

Definition module_format env why :=
  match why with
  | StaticClass => module_static env
  | MissingModule => module_missing env
  | UnmatchedDefinition => module_unmatched env
  end.

Definition module_error_call env why (a : loc) :=
  type_name_call (module_report env) (module_type_error env) (module_format env why)
    struct__typeobject (use{PtrOp} (Val a))%E.

Section Error.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition module_problem_at why w cls :=
    match why with
    | StaticClass => heap_type model w cls = false
    | MissingModule => heap_type model w cls = true ∧ associated model w cls = None
    | UnmatchedDefinition => ∃ def, find_module model (ByDefinition def) cls w = None
    end.

  (* The checked adapter has the one-string call shape of these three
     diagnostics. Formatting and exception allocation remain external. *)
  Definition module_error_spec env why : iProp Σ :=
    (□ ∀ h cls w, ⌜usable model w cls⌝ -∗ ⌜module_problem_at why w cls⌝ -∗
      receiver h cls -∗ runtime w None -∗
      ∃ name exc q bytes, ⌜has_layout_loc (module_type_error env) void*⌝ ∗
        module_type_error env ↦{q} val_of_loc exc ∗ ptr_field h struct__typeobject "tp_name" name ∗
        cstring name bytes ∗ cstring (module_format env why) (module_message why) ∗
        (module_type_error env ↦{q} val_of_loc exc -∗ ptr_field h struct__typeobject "tp_name" name -∗
          cstring name bytes -∗ cstring (module_format env why) (module_message why) -∗
          WP Call (Val (module_report env)) [Val exc;Val (module_format env why);Val name]
            {{ _, ∃ e after, ⌜fail model (module_reason why) cls w e after⌝ ∗
              receiver h cls ∗ runtime after (Some e) }}))%I.

  Lemma wp_module_error env why a h cls w :
    has_layout_loc a void* -> usable model w cls -> module_problem_at why w cls ->
    module_error_spec env why -∗ a ↦ val_of_loc h -∗ receiver h cls -∗ runtime w None -∗
    WP module_error_call env why a {{ _,
       ∃ e after, ⌜fail model (module_reason why) cls w e after⌝ ∗
         a ↦ val_of_loc h ∗ receiver h cls ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Ha Hcls Hproblem) "#Herr Ha Hh Hw".
    iDestruct ("Herr" $! h cls w with "[] [] Hh Hw") as
      (name exc q bytes Hcell) "(Hcell & Hname & Hbytes & Hfmt & Hcall)"; try done.
    iPoseProof (read_local a h Ha) as "#Hlocal".
    iApply (wp_type_name_call _ _ _ struct__typeobject _ _ _ _ _ _ _ ltac:(by eexists) Hcell
      with "Hlocal Ha Hcell Hname"). iIntros "Ha Hcell Hname".
    iApply (wp_wand with "(Hcall Hcell Hname Hbytes Hfmt)").
    iIntros (u) "H". iDestruct "H" as (e after Hfail) "[Hh Hw]".
    iExists e, after. by iFrame.
  Qed.
End Error.
