From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack.

(* An embedded language retains its own code and return address
   representations. The shared stack needs only these two maps. *)
Definition map_command {Id E A B C D} (code : A -> C) (save : B -> D)
    (action : command Id E A B) : command Id E C D :=
  match action with
  | Continue next err => Continue (code next) err
  | Request f xs k => Request f xs (save k)
  | Respond out => Respond out
  end.

Lemma indicator_map {Id E A B C D} (code : A -> C) (save : B -> D)
    (act : command Id E A B) :
  indicator (map_command code save act) = indicator act.
Proof. by destruct act. Qed.

Record participant (W Id E Label C K : Type) := Participant {
  launch : Label -> Id -> list Id -> C;
  move : C -> W * option E -> command Id E C K -> W -> Prop;
  restore : K -> api_result Id E -> C
}.
Arguments Participant {W Id E Label C K} _ _ _.
Arguments launch {W Id E Label C K} _.
Arguments move {W Id E Label C K} _.
Arguments restore {W Id E Label C K} _.

(* All non-Python entries, including the fallback for unsupported
   calling conventions, are supplied by the second participant. *)
Section Sum.
  Context {W Id E Frame Native A B C D : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.
  Local Notation code := (A + C)%type.
  Local Notation slot := (B + D)%type.
  Local Notation signal := (command Id E code slot).

  Definition start_mixed (k : destination Frame Native) f xs : code :=
    match k with
    | PythonFrame key => inl (launch python key f xs)
    | NativeEntry key => inr (launch native (Some key) f xs)
    | OtherEntry => inr (launch native None f xs)
    end.

  Definition move_mixed (c : code) σ (act : signal) w :=
    match c with
    | inl a => ∃ op, move python a σ op w ∧ act = map_command inl inl op
    | inr b => ∃ op, move native b σ op w ∧ act = map_command inr inr op
    end.

  Definition resume_mixed (k : slot) out : code :=
    match k with
    | inl a => inl (restore python a out)
    | inr b => inr (restore native b out)
    end.

  Definition mixed := Procedures choose start_mixed move_mixed resume_mixed.
End Sum.
