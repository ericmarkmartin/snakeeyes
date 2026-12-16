From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ServiceUse StoredForward StoredScan.

(* Only the analysis carries a summary state. The runtime continues
   to evaluate the ordinary expression instructions. Each successful
   effect must establish a summary valid for the following operand. *)
Module Preview.
  Import Forwarding.

  Record profile (Q Id : Type) := Profile {
    inspect : Q -> service_use Id -> answer (datum Id * Q);
    invoke : Q -> Id -> list Id -> answer (Id * Q)
  }.
  Arguments Profile {Q Id} _ _.
  Arguments inspect {Q Id} _ _ _.
  Arguments invoke {Q Id} _ _ _ _.

  Section Operations.
    Context {Q Id : Type}.
    Variable policy : profile Q Id.

    Definition object_result (ans : answer (Id * Q)) :=
      match ans with
      | Known (x,q) => Known (ObjectValue x,q)
      | Unknown => Unknown
      | Impossible => Impossible
      end.

    Definition literal q (v : option (datum Id)) : answer (datum Id * Q) :=
      match v with Some x => Known (x,q) | None => Unknown end.

    Definition inspect_op table inputs q op (args : list (datum Id)) :=
      match op,args with
      | ResolveGlobal, [ObjectValue name] => inspect policy q (GlobalRead name)
      | LookupAttribute, [ObjectValue x;ObjectValue name] =>
          inspect policy q (AttributeRead x name)
      | MeasureLength, [ObjectValue x] => inspect policy q (LengthRead x)
      | MakeInteger, [ScalarValue z] => inspect policy q (IntegerBuild z)
      | InvokeObject _, ObjectValue f :: vs =>
          match as_objects vs with
          | Some xs => object_result (invoke policy q f xs)
          | None => Unknown
          end
      | _,_ => literal q (service_output table inputs op)
      end.

    Context {W : Type}.
    Variable api : expression_runtime W Id.
    Variable rel : Q -> W -> Prop.

    Definition operation (request : service_use Id) :=
      match request with
      | GlobalRead name => global_effect api (ObjectValue name)
      | AttributeRead x name => attribute_effect api (ObjectValue x) (ObjectValue name)
      | LengthRead x => measure_effect api (ObjectValue x)
      | IntegerBuild z => wrap_effect api (ScalarValue z)
      end.

    Definition services_valid :=
      ∀ q request w v t, rel q w -> operation request w (Returned v) t ->
        predicts rel (inspect policy q request) v t.
    Definition calls_valid :=
      ∀ q f xs w v t, rel q w -> call_object api f xs w (Returned v) t ->
        predicts rel (invoke policy q f xs) v t.

    Lemma literal_sound q w x v t :
      rel q w -> option_effect (E:=Id) x w (Returned v) t -> predicts rel (literal q x) v t.
    Proof. destruct x; last done. by intros H [[= ->] ->]. Qed.

    Theorem step_sound table inputs q op args w v t :
      services_valid -> calls_valid ->
      rel q w -> perform api table inputs op args w (Returned v) t ->
      predicts rel (inspect_op table inputs q op args) v t.
    Proof.
      intros Hservices Hcalls Hw.
      destruct op as [i|i|i| | |n|z| |].
      - destruct args; [by apply literal_sound|done].
      - destruct args; [by apply literal_sound|done].
      - destruct args; [by apply literal_sound|done].
      - destruct args as [|[name|] [|u more]]; try done.
        exact (Hservices _ (GlobalRead name) _ _ _ Hw).
      - destruct args as [|[x|] [|[name|] [|u more]]]; try done.
        exact (Hservices _ (AttributeRead x name) _ _ _ Hw).
      - destruct args as [|[f|] vs]; try done.
        cbn [perform call_effect inspect_op]. destruct (as_objects vs) as [xs|]; last done.
        intros Hrun%lift_value_exact. destruct Hrun as ([y|e] & Hrun & [= ->]).
        specialize (Hcalls _ _ _ _ _ _ Hw Hrun).
        by destruct (invoke policy q f xs) as [[a b]| |]; cbn in *; naive_solver.
      - destruct args; last done. by intros [[= ->] ->].
      - destruct args as [|[x|] [|u more]]; try done.
        exact (Hservices _ (LengthRead x) _ _ _ Hw).
      - destruct args as [|[|value] [|u more]]; try done.
        exact (Hservices _ (IntegerBuild value) _ _ _ Hw).
    Qed.
  End Operations.
End Preview.
