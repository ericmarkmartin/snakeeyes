From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Text MethodDef.

Record member_def := MemberDef {
  member_name : text;
  member_type : Z;
  member_offset : Z;
  member_flags : Z;
  member_doc : option text
}.

Definition read_only d := Z.testbit (member_flags d) 0.
Definition audit_read d := Z.testbit (member_flags d) 1.
Definition relative d := Z.testbit (member_flags d) 3.

Record getset_def (Fn Closure : Type) := GetSetDef {
  getset_name : text;
  read_code : option Fn;
  write_code : option Fn;
  getset_doc : option text;
  closure : option Closure
}.
Arguments GetSetDef {Fn Closure} _ _ _ _ _.
Arguments getset_name {Fn Closure} _.
Arguments read_code {Fn Closure} _.
Arguments write_code {Fn Closure} _.
Arguments getset_doc {Fn Closure} _.
Arguments closure {Fn Closure} _.

Inductive descriptor_kind := InstanceMethod | ClassMethod | Member | GetSet.
Inductive declaration (Fn Closure : Type) :=
| MethodDefinition (classmethod : bool) (method : method_def Fn)
| MemberDefinition (member : member_def)
| GetSetDefinition (getset : getset_def Fn Closure).
Arguments MethodDefinition {Fn Closure} _ _.
Arguments MemberDefinition {Fn Closure} _.
Arguments GetSetDefinition {Fn Closure} _.

Definition descriptor_tag {Fn C} (d : declaration Fn C) :=
  match d with
  | MethodDefinition false _ => InstanceMethod
  | MethodDefinition true _ => ClassMethod
  | MemberDefinition _ => Member
  | GetSetDefinition _ => GetSet
  end.

Definition declaration_name {Fn C} (d : declaration Fn C) :=
  match d with
  | MethodDefinition _ def => method_name def
  | MemberDefinition def => member_name def
  | GetSetDefinition def => getset_name def
  end.

Definition is_data {Fn C} (d : declaration Fn C) :=
  match d with MethodDefinition _ _ => false | _ => true end.
