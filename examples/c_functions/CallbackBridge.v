From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack Participants.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeStart NativePair.
From SnakeEyes.Examples.CFunctions Require Import Code.

Record symbols := Symbols {
  echo_at : addr;
  relay_at : addr;
  increment_at : addr;
  invoke_at : addr;
  different_imports : increment_at ≠ invoke_at
}.

Definition method_address (syms : symbols) (key : callback) :=
  match key with Echo => echo_at syms | Relay => relay_at syms end.
Definition method_body (syms : symbols) (key : callback) :=
  match key with
  | Echo => impl_client_echo (fn_loc (increment_at syms))
  | Relay => impl_client_relay (fn_loc (invoke_at syms))
  end.

Definition linked (syms : symbols) (σ : state) :=
  (∀ key, σ.(st_fntbl) !! method_address syms key = Some (method_body syms key)) ∧
  σ.(st_fntbl) !! increment_at syms = None ∧ σ.(st_fntbl) !! invoke_at syms = None.

Section Methods.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W -> W.

  (* Both methods have the unbound METH_O convention. The Python call
     chooses the entry. The C program receives null self and a pointer
     to the actual positional argument. *)
  Definition method_entry (key : callback) (_ : Id) (xs : list Id) :=
    match xs with
    | [x] => Some (invoke_c (method_address syms key)
        (pair_values NULL_loc (address_of ptr x)))
    | _ => None
    end.

  (* Py_IncRef and PyObject_CallNoArgs are the two external imports.
     An increment has an explicit effect on the runtime world. A call
     must transfer control to the selected object's implementation. *)
  Inductive method_import : addr -> list val -> W -> option Id -> service Id -> W -> Prop :=
  | RetainValue x w :
      method_import (increment_at syms) [object_value ptr x] w None
        (Immediate VOID None) (retain x w)
  | InvokeValue x w :
      method_import (invoke_at syms) [object_value ptr x] w None
        (Invoke x []) w.

  Lemma retain_effect x w :
    serves method_import (increment_at syms) [object_value ptr x] w None
      (Immediate VOID None) (retain x w).
  Proof.
    intros s u. split; last by intros [-> ->]; constructor.
    intros H. have Hne := different_imports syms. inversion H; subst; last congruence.
    by apply (different_objects ptr) in H0; subst.
  Qed.

  Lemma invoke_effect x w :
    serves method_import (invoke_at syms) [object_value ptr x] w None
      (Invoke x []) w.
  Proof.
    intros s u. split; last by intros [-> ->]; constructor.
    intros H. have Hne := different_imports syms. inversion H; subst; first congruence.
    by apply (different_objects ptr) in H0; subst.
  Qed.

  Definition methods (fallback : positional W Id Id) :=
    caesium_participant ptr method_entry method_import fallback.
End Methods.
