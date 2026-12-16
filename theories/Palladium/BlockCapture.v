From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  FrameSteps Block BlockControl BlockCheck BlockProgram SavedGlobalModel SavedGlobalProgram.

Local Open Scope string_scope.

(* def outer(switch,x,y):
       saved = target
       value = switch(x)
       return saved(value, value, target(y), value)
   The second version reads target again in place of saved.
   The initial lookup and callback still run in both versions. *)
Definition use_target (refresh : bool) : Expr.expression string :=
  if refresh then Expr.Global 0 else Expr.Local "saved".

Definition use_value := Expr.Local "value".
Definition captured_return refresh :=
  Expr.Call (use_target refresh) [use_value;use_value;target_call;use_value].
Definition captured_block refresh :=
  Block [("saved",Expr.Global 0); ("value",switch_call)]
    (Body 9 ["switch";"x";"y"] target_table (Expr.Return (captured_return refresh))).
Definition capture_blocks refresh key :=
  match key with
  | Outer => captured_block refresh
  | Switch | Pick => Block [] (global_bodies key)
  end.
Definition capture_program refresh := block_program global_dispatch binding_api (capture_blocks refresh) 7.
Definition capture_calls refresh := stack_semantics (capture_program refresh).
Definition capture_api refresh := replace_calls binding_api (call (capture_calls refresh)).

Definition load_target := [LoadNameLiteral 0;ResolveGlobal].
Definition bind_switch := [ReadLocal 1;ReadLocal 2;InvokeObject 1].
Definition repeated_arguments :=
  [ReadLocal 0;ReadLocal 0;LoadNameLiteral 0;ResolveGlobal;
   ReadLocal 4;InvokeObject 1;ReadLocal 0;InvokeObject 4].
Definition capture_code (refresh : bool) :=
  SaveCode load_target (SaveCode bind_switch
    (ReturnCode ((if refresh then load_target else [ReadLocal 1]) ++ repeated_arguments))).

Example capture_checked refresh :
  object_block (captured_block refresh) 3 = Some (capture_code refresh).
Proof. by destruct refresh. Qed.

(* Both shadowing and scalar locals are internal to the block.
   A raw length cannot be returned as an object by accident. *)
Definition shadow_length (boxed : bool) : local_block string nat :=
  Block [("x",Expr.RawLength (Expr.Local "x"))]
    (Body 9 ["x"] (Pools [] []) (Expr.Return
      (if boxed then Expr.BoxInteger (Expr.Local "x") else Expr.Local "x"))).

Example checked_shadow :
  object_block (shadow_length true) 1 = Some
    (SaveCode [ReadLocal 0;MeasureLength] (ReturnCode [ReadLocal 0;MakeInteger])).
Proof. reflexivity. Qed.

Example reject_unboxed_object : object_block (shadow_length false) 1 = None.
Proof. reflexivity. Qed.
