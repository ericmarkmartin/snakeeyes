From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain.

(* The shared loop for constructing a sequence and building a call
   stack. Completing a prefix can publish a container or call arbitrary
   code. Cancellation occurs after processing all the unused arguments. *)
Section Collect.
  Context {W O E R : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable write : R -> O -> W -> R -> W -> Prop.
  Variable cancel : R -> E -> W -> W -> Prop.
  Local Notation task := (effect W O E).
  Variable done : R -> task.

  Fixpoint collect (jobs : list task) (r : R) : task :=
    λ w out after,
      match jobs with
      | [] => done r w out after
      | make :: more =>
          exists got mid, make w got mid /\
          match got with
          | Returned x => exists next written, write r x mid next written /\
                              collect more next written out after
          | Raised original => exists e cleaned, out = Raised e /\
                discard m replace more original mid e cleaned /\ cancel r e cleaned after
          end
      end.

End Collect.
