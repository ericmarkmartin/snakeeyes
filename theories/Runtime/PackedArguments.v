From Stdlib Require Import ssreflect.
From stdpp Require Import list gmap.
From SnakeEyes.Runtime Require Import Result Effects OnError Calls VectorArguments VectorCall.

(* Expanding a positional tuple plus a nonempty dictionary produces a
   tuple of keyword names and the flattened arguments. Keys are edges
   from that tuple. There is one separately held value per occurrence. *)
Definition expanded_args (Id : Type) := (Id * vector_args Id)%type.

Definition expanded_refs {Id} (arg : expanded_args Id) :=
  vector_values arg.2 ++ [arg.1].

Lemma expanded_order {Id} (names : Id) xs kws :
  expanded_refs (names, VectorArgs xs kws) = xs ++ kws.*2 ++ [names].
Proof. by rewrite /expanded_refs /vector_values /= app_assoc. Qed.

Lemma expanded_members {Id} (arg : expanded_args Id) :
  vector_members (Some arg.1) arg.2 = expanded_refs arg ++ vector_keys arg.2.
Proof. by rewrite /expanded_refs /vector_members -app_assoc. Qed.

Section Expansion.
  Context {W Id E : Type}.
  Variable prepare : effect W (expanded_args Id) E.
  Variable apply_args : vector_args Id -> effect W Id E.
  Variable drop : Id -> option E -> W -> W -> Prop.

  Definition drop_expanded (arg : expanded_args Id) := release_all drop (expanded_refs arg).

  Definition expanded_call :=
    chain prepare (λ arg, cleanup drop_expanded arg (apply_args arg.2)).

  Lemma expanded_failure w err after :
    prepare w (Raised err) after -> expanded_call w (Raised err) after.
  Proof. intros H. by apply chain_raised; left. Qed.

  Lemma expanded_invoke w arg mid out last after :
    prepare w (Returned arg) mid -> apply_args arg.2 mid out last ->
    drop_expanded arg (pending out) last after -> expanded_call w out after.
  Proof. intros Hp Hcall Hdrop. exists (Returned arg), mid. split; first done. by exists last. Qed.

  Lemma expanded_raised w err after :
    expanded_call w (Raised err) after <->
      prepare w (Raised err) after ∨
      ∃ arg mid last, prepare w (Returned arg) mid ∧ apply_args arg.2 mid (Raised err) last ∧
        drop_expanded arg (Some err) last after.
  Proof. rewrite /expanded_call chain_raised. firstorder. Qed.

  (* A result alias is legal. Neither successful cleanup nor callbacks
     require the input dictionary to still contain the copied keys. *)
  Lemma expanded_returned w y after :
    expanded_call w (Returned y) after <->
      ∃ arg mid last, prepare w (Returned arg) mid ∧ apply_args arg.2 mid (Returned y) last ∧
        drop_expanded arg None last after.
  Proof. rewrite /expanded_call chain_returned. firstorder. Qed.

  Lemma expanded_release_order names xs kws err w after :
    drop_expanded (names,VectorArgs xs kws) err w after <->
      ∃ first last, release_all drop xs err w first ∧
        release_all drop kws.*2 err first last ∧ drop names err last after.
  Proof.
    rewrite /drop_expanded expanded_order release_append.
    split.
    - intros (first & Hpos & Hrest). apply release_append in Hrest as (last & Hkeys & Hlast).
      destruct Hlast as (mid & Hname & ->). by exists first, last.
    - intros (first & last & Hpos & Hkeys & Hlast). exists first. split; first done.
      apply release_append. exists last. split; first done. by exists after.
  Qed.
End Expansion.

Section Packed.
  Context {W Key S E : Type} `{Countable Id}.
  Variable m : vector_model W Id Key S E.

  Definition expanded_ready w (arg : expanded_args Id) :=
    vector_keywords arg.2 ≠ [] ∧ valid_vector (name_key m w) (heap_of m w) (Some arg.1) arg.2.

  Definition expanded_vector f := vector_function (methods m) (keyword_call m) f.

  (* Packed calls may observe the original argument objects. To replace
     one by expansion, prove that all its implementation outcomes,
     including failures during preparation and effects of disposal,
     are allowed by the chosen model. *)
  Definition expanded_refines prepare drop f args kw w :=
    ∀ out after, expanded_call prepare (expanded_vector f) drop w out after ->
      invoke (calls m) VectorCall f (Some args) (Some kw) w out after.

  Lemma expanded_correct prepare drop f args kw w out after :
    dispatch (calls m) w f = VectorCall ->
    expanded_refines prepare drop f args kw w ->
    expanded_call prepare (expanded_vector f) drop w out after ->
    apply_call (calls m) f (Some args) (Some kw) w out after.
  Proof.
    intros Hroute Href Hrun. rewrite /apply_call Hroute.
    split; first by apply Href. by destruct out.
  Qed.
End Packed.
