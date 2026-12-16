From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack Participants.

(* An abstract implementation of the two METH_O examples. Native code
   may return immediately, suspend to invoke another function, or
   forward a completed call. No C addresses are needed for these steps. *)
Inductive native_code (Id E : Type) :=
| EchoBody (x : Id)
| RelayBody (x : Id)
| ForwardExit (out : api_result Id E)
| ExternalBody (f : Id) (xs : list Id).
Arguments EchoBody {Id E} _.
Arguments RelayBody {Id E} _.
Arguments ForwardExit {Id E} _.
Arguments ExternalBody {Id E} _ _.

Section Native.
  Context {W Id E : Type}.
  Variable fallback : positional W Id E.
  Local Notation code := (native_code Id E).
  Local Notation signal := (command Id E code unit).

  Definition start_callback (entry : option callback) f xs : code :=
    match entry, xs with
    | Some Echo, [x] => EchoBody x
    | Some Relay, [x] => RelayBody x
    | _, _ => ExternalBody f xs
    end.

  Inductive step_callback : code -> W * option E -> signal -> W -> Prop :=
    | EchoStep x w :
        step_callback (EchoBody x) (w,None) (Respond (Returned x)) w
    | RelayStep x w :
        step_callback (RelayBody x) (w,None) (Request x [] tt) w
    | ForwardStep out w :
        step_callback (ForwardExit out) (w,pending out) (Respond out) w
    | ExternalStep f xs w out after :
        fallback f xs w out after ->
        step_callback (ExternalBody f xs) (w,None) (Respond out) after.

  Definition callbacks := Participant start_callback step_callback (λ _, ForwardExit).
End Native.
