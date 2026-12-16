From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Objects Calls
  VectorArguments VectorCall VariadicCalls.

(* The sentinel belongs to the language binding. On the method route
   move the name to the target position and leave the receiver in
   the argument vector. Dispatch decides whether it gets forwarded. *)
Definition arrange {A} (kind : vector_entry) (actual : list A) : option (A * list A) :=
  match kind, actual with
  | FunctionEntry, f :: xs => Some (f,xs)
  | MethodEntry, x :: name :: xs => Some (name,x :: xs)
  | _, _ => None
  end.

Lemma arrange_map {A B} (f : A -> B) kind actual a xs :
  arrange kind actual = Some (a,xs) ->
  arrange kind (f <$> actual) = Some (f a,f <$> xs).
Proof.
  destruct kind, actual as [|x [|y tail]]; simpl; try discriminate;
    by intros [= <- <-].
Qed.

Lemma arrange_members {A} kind actual (a : A) xs :
  arrange kind actual = Some (a,xs) -> (a :: xs) ≡ₚ actual.
Proof.
  destruct kind, actual as [|x [|y tail]]; simpl; try discriminate;
    intros [= <- <-]; try done. apply perm_swap.
Qed.

Definition through {W E Id} (kind : vector_entry) (call : Id -> vector_args Id -> effect W Id E)
    (actual : list Id) : effect W Id E :=
  match arrange kind actual with
  | Some (f,xs) => call f (VectorArgs xs [])
  | None => λ _ _ _, False
  end.

Section Calls.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable v : vector_model W Id Key Slot E.

  Definition allowed kind w (actual : list Id) :=
    match kind, actual with
    | FunctionEntry, _ :: xs => fits_stack false (length xs)
    | MethodEntry, _ :: name :: xs =>
        fits_stack true (length xs) ∧ is_text (calls v) w name
    | _, _ => False
    end.

  (* Unlike [allowed], eligibility depends only on the shape of the
     arguments and the name. A concrete ABI must also bound its arity. *)
  Definition eligible kind w (actual : list Id) :=
    match kind, actual with
    | FunctionEntry, _ :: _ => True
    | MethodEntry, _ :: name :: _ => is_text (calls v) w name
    | _, _ => False
    end.

  Lemma eligible_route {A} (f : A -> Id) kind w actual :
    eligible kind w (f <$> actual) ->
    ∃ a xs, arrange kind actual = Some (a,xs).
  Proof. destruct kind, actual as [|x [|y tail]]; try done; intros _; by do 2 eexists. Qed.

  Lemma eligible_ready kind w actual a xs :
    eligible kind w actual -> arrange kind actual = Some (a,xs) ->
    Forall (live (heap_of v w)) xs ->
    ready v kind w a None (VectorArgs xs []).
  Proof.
    intros Hok Hshape Hlive. split.
    - apply valid_without_names. done.
    - destruct kind; first done. destruct actual as [|x [|y tail]]; try done.
      injection Hshape as <- <-. done.
  Qed.

  Lemma allowed_eligible kind w xs : allowed kind w xs -> eligible kind w xs.
  Proof. destruct kind, xs as [|x [|y tail]]; try done. by intros [_ ?]. Qed.

  Definition invoke_objects kind := through kind (perform v kind).

  Lemma allowed_arrange {A} (f : A -> Id) kind w actual :
    allowed kind w (f <$> actual) ->
    ∃ a xs, arrange kind actual = Some (a,xs).
  Proof. intros Hok. apply (eligible_route f kind w actual). by apply allowed_eligible. Qed.

  Lemma ready_arranged kind w actual a xs :
    allowed kind w actual -> arrange kind actual = Some (a,xs) ->
    Forall (live (heap_of v w)) xs ->
    ready v kind w a None (VectorArgs xs []).
  Proof. intros Hok. apply (eligible_ready kind w actual). by apply allowed_eligible. Qed.
End Calls.

Section Compatibility.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.

  Lemma allowed_exact kind w actual :
    allowed (vectors m) kind w actual = arguments_ok m kind w actual.
  Proof. done. Qed.

  Lemma invoke_objects_exact kind actual :
    invoke_objects (vectors m) kind actual = by_objects m kind actual.
  Proof. by destruct kind, actual as [|x [|y tail]]. Qed.
End Compatibility.
