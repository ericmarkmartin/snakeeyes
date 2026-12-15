From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Text Lookup Names Calls Methods
  Indexed Construction TuplePack BuildValue VectorArguments VectorCall.

Record variadic_model (W Id Key Slot E : Type) `{Countable Id} := VariadicModel {
  vectors : vector_model W Id Key Slot E;
  builder : build_model W Id E;
  names : name_model W Id E;
  not_callable : Id -> W -> E -> W -> Prop
}.
Arguments variadic_model _ _ _ _ _ {_ _}.
Arguments vectors {W Id Key Slot E _ _} _.
Arguments builder {W Id Key Slot E _ _} _.
Arguments names {W Id Key Slot E _ _} _.
Arguments not_callable {W Id Key Slot E _ _} _.

(* The pinned stack has five entries. The ObjArgs method route may
   insert the receiver, so its precondition reserves an extra slot. *)
Definition fits_stack (method : bool) (n : nat) :=
  (if method then S n else n) <= 5.

Section Operations.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.
  Local Notation v := (vectors m).
  Local Notation b := (builder m).
  Local Notation drop := (BuildValue.release b).
  Local Notation route := (dispatch (calls v)).
  Implicit Types (f x name : Id) (args : list (ownership * Id)) (xs : list Id).

  Definition objects f xs := direct v f (VectorArgs xs []).
  Definition method_objects x name xs := method v name x (VectorArgs xs []).

  Definition tuple_items w x :=
    contents (arrays (construction (tuples b))) TuplePayload w x.

  (* A single tuple, including a subclass, is expanded for backward
     compatibility. Tuple storage is read without calling __iter__. *)
  Definition expand w xs :=
    match xs with
    | [x] => match tuple_items w x with Some ys => ys | None => xs end
    | _ => xs
    end.

  Fixpoint release_stack xs err (w after : W) : Prop :=
    match xs with
    | [] => after = w
    | x :: rest => exists mid, drop x err w mid /\ release_stack rest err mid after
    end.

  Definition apply_stack f xs : effect W Id E := λ w out after,
    exists mid, objects f (expand w xs) w out mid /\ release_stack xs (pending out) mid after.

  Definition formatted f how args : effect W Id E :=
    match how with
    | Automatic => apply_stack f args.*2
    | ExplicitTuple => chain (build b ExplicitTuple args) (λ t, apply_stack f [t])
    end.

  (* Lookup and the preflight callability check precede argument
     conversion. The boolean records whether transfers took place. *)
  Definition named_with x key (start : Id -> bool -> effect W Id E)
      (used : bool) : effect W Id E :=
    λ w out after, exists found mid, read_name (names m) Attribute x key w found mid /\
    match found with
    | Raised e => used = false /\ out = Raised e /\ after = mid
    | Returned f => exists last,
        (match route mid f with
         | NotCallable => used = false /\ reject (not_callable m f) mid out last
         | _ => start f used mid out last
         end) /\ drop f (pending out) last after
    end.

  Definition named x key how args :=
    named_with x key (λ f used w out after, used = true /\ formatted f how args w out after).

  Lemma objects_method_entry x name xs :
    method_objects x name xs = perform v MethodEntry name (VectorArgs (x :: xs) []).
  Proof. done. Qed.

  Lemma automatic_empty f w out after :
    formatted f Automatic [] w out after <-> objects f [] w out after.
  Proof.
    split; [by intros (mid & Hcall & ->)|intros Hstep; by exists after].
  Qed.

  Lemma automatic_tuple f mode x xs w out after :
    tuple_items w x = Some xs ->
    formatted f Automatic [(mode,x)] w out after <->
    cleanup drop x (objects f xs) w out after.
  Proof.
    intros Hstep. rewrite /formatted /apply_stack /expand /= Hstep /cleanup.
    split; [intros (mid & Hcall & last & Hdrop & ->); by exists mid|].
    intros (mid & Hcall & Hdrop). exists mid. split; first done. by exists after.
  Qed.

  Lemma automatic_other f mode x w out after :
    tuple_items w x = None ->
    formatted f Automatic [(mode,x)] w out after <->
    cleanup drop x (objects f [x]) w out after.
  Proof.
    intros Hstep. rewrite /formatted /apply_stack /expand /= Hstep /cleanup.
    split; [intros (mid & Hcall & last & Hdrop & ->); by exists mid|].
    intros (mid & Hcall & Hdrop). exists mid. split; first done. by exists after.
  Qed.

  (* With parentheses only the temporary outer tuple is unpacked. *)
  Lemma grouped f args w out after :
    formatted f ExplicitTuple args w out after <->
    chain (build b ExplicitTuple args) (λ t, cleanup drop t (objects f args.*2)) w out after.
  Proof.
    split; intros (r & mid & Hbuild & Hrest); exists r, mid; split; first done.
    - destruct r as [t|e]; last done.
      by apply (proj1 (automatic_tuple f Retain t _ mid out after (tuple_contents _ _ _ _ _ Hbuild))).
    - done.
    - destruct r as [t|e]; last done.
      by apply (proj2 (automatic_tuple f Retain t _ mid out after (tuple_contents _ _ _ _ _ Hbuild))).
  Qed.

  Lemma named_success x key how args used w y after :
    named x key how args used w (Returned y) after -> used = true.
  Proof.
    intros ([f|e] & mid & _ & Hstep); last by destruct Hstep as [_ [Hstep _]].
    destruct Hstep as (last & Hstep & _). destruct (route mid f); try by apply Hstep.
    destruct Hstep as [_ [e [Hstep _]]]. discriminate.
  Qed.

  Lemma named_before x key how args w out after :
    named x key how args false w out after ->
    exists e, out = Raised e /\
      (read_name (names m) Attribute x key w (Raised e) after \/
       exists f mid last, read_name (names m) Attribute x key w (Returned f) mid /\
         route mid f = NotCallable /\ not_callable m f mid e last /\ drop f (Some e) last after).
  Proof.
    intros ([f|e] & mid & Hread & Hstep).
    - destruct Hstep as (last & Hstep & Hdrop). destruct (route mid f) eqn:Hr;
        try by destruct Hstep as [Hstep _].
      destruct Hstep as [_ [e [-> Herror]]]. exists e. split; first done. right.
      by exists f, mid, last.
    - destruct Hstep as [_ [-> ->]]. exists e. split; first done. by left.
  Qed.

  Lemma known_method x key how args w f mid used out after :
    (forall r s, read_name (names m) Attribute x key w r s -> r = Returned f /\ s = mid) ->
    route mid f ≠ NotCallable ->
    named x key how args used w out after ->
    used = true /\ cleanup drop f (formatted f how args) mid out after.
  Proof.
    intros Hread Hok (r & s & Hstep & Hrest). destruct (Hread _ _ Hstep) as [-> ->].
    destruct Hrest as (last & Hcall & Hdrop). destruct (route mid f); last done;
      destruct Hcall as [-> Hcall]; (split; [done|by exists last]).
  Qed.
End Operations.

Section Entries.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.
  Local Notation v := (vectors m).

  (* Actuals here exclude the sentinel. The first position is the
     callable, or the receiver followed by the method name. *)
  Definition arguments_ok kind w (actual : list Id) :=
    match kind, actual with
    | FunctionEntry, _ :: xs => fits_stack false (length xs)
    | MethodEntry, _ :: name :: xs =>
        fits_stack true (length xs) /\ is_text (calls v) w name
    | _, _ => False
    end.

  Definition by_objects kind (actual : list Id) : effect W Id E :=
    match kind, actual with
    | FunctionEntry, f :: xs => objects m f xs
    | MethodEntry, x :: name :: xs => method_objects m x name xs
    | _, _ => λ _ _ _, False
    end.

  Definition by_format x (key : option text) how args used : effect W Id E :=
    match key with
    | Some key => named m x key how args used
    | None => λ w out after, used = true /\ formatted m x how args w out after
    end.

  Lemma transfers_unread x key how args w out after :
    by_format x key how args false w out after ->
    is_Some key /\ exists e, out = Raised e.
  Proof.
    destruct key as [key|]; last by intros [[=] _].
    intros Hnamed. destruct (named_before _ _ _ _ _ _ _ _ Hnamed) as (e & -> & _).
    split; by eexists.
  Qed.
End Entries.
