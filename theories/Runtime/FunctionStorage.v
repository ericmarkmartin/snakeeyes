From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects ObjectTable Result Effects MethodDef CFunctions.

Definition function_world (Id Fn : Type) `{Countable Id} := table_world Id (builtin Id Fn).
Arguments function_world _ _ {_ _}.

Section Implementation.
  Context {Fn E : Type} `{Countable Id}.
  Local Notation W := (function_world Id Fn).
  Variable class_of : builtin Id Fn -> Id.
  Variable no_memory : W -> E -> W -> Prop.
  Variable invalid : method_def Fn -> invalid_method -> W -> E -> W -> Prop.
  Variable wrong : Id -> W -> E -> W -> Prop.

  Definition describe (b : builtin Id Fn) := as_record (class_of b) b.

  Definition insert_function b (_ : convention) : effect W Id E :=
    λ w out after, match out with
    | Returned f => table_heap w !! f = None /\ record_valid (table_heap w) (describe b) /\
                    after = install_row describe w f b
    | Raised e => no_memory w e after
    end.

  Definition implementation : function_model W Id Fn E :=
    FunctionModel (λ w f, rows w !! f) (λ w, is_class (table_heap w))
      insert_function invalid wrong.
End Implementation.
