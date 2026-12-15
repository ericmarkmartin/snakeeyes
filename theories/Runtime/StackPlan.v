From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed Names VectorCall BuildValue
  BuildDrain BuildGroup BuildPlan BuildUnits VariadicCalls StackCall.

(* One object model determines both temporary containers and the
   expansion and release of arguments passed to vector dispatch. *)
Record model (W Id Key Slot E : Type) `{Countable Id} := Model {
  units : BuildUnits.model W Id E;
  vector : vector_model W Id Key Slot E;
  lookup : name_model W Id E;
  invalid : Id -> W -> E -> W -> Prop;
  memory : stack_memory W E
}.
Arguments model _ _ _ _ _ {_ _}.
Arguments Model {W Id Key Slot E _ _} _ _ _ _ _.
Arguments units {W Id Key Slot E _ _} _.
Arguments vector {W Id Key Slot E _ _} _.
Arguments lookup {W Id Key Slot E _ _} _.
Arguments invalid {W Id Key Slot E _ _} _.
Arguments memory {W Id Key Slot E _ _} _.

Section Operations.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable m : model W Id Key Slot E.
  Local Notation u := (units m).
  Local Notation core := (BuildUnits.objects u).
  Local Notation task := (effect W Id E).
  Definition variadic := VariadicModel W Id Key Slot E _ _ (vector m) core (lookup m) (invalid m).

  Context {A : Type}.
  Variable leaf : A -> task.
  Definition jobs := emit leaf (assemble core (replace_error u) (arrays u) (dictionaries u)).
  Definition invoke x key (p : plan A) :=
    call variadic (replace_error u) (memory m) x key (jobs p).

  Lemma arity p : length (jobs p) = count p.
  Proof. by apply emitted_count. Qed.

  Lemma local_call x p used w out after :
    fits_stack false (count p) ->
    invoke x None p used w out after <->
    used = true /\ process variadic (replace_error u) x (jobs p) w out after.
  Proof. intros Hn. apply local_stack. by rewrite arity. Qed.

  Lemma unread x p w out after :
    invoke x None p false w out after <->
    ~fits_stack false (count p) /\
      exists e, out = Raised e /\ reserve (memory m) (count p) w (Raised e) after.
  Proof. rewrite -arity. by apply reserve_failure. Qed.

  Lemma called x key p w y after used :
    invoke x key p used w (Returned y) after -> used = true.
  Proof. by apply success. Qed.

  (* Raw argument count is immaterial to the allocation test. *)
  Lemma block_local x b p used w out after :
    invoke x None (Block b p EndPlan) used w out after -> used = true.
  Proof.
    have Hn : fits_stack false (count (Block b p EndPlan)) by repeat constructor.
    rewrite (local_call _ _ _ _ _ _ Hn). by intros [-> _].
  Qed.
End Operations.
