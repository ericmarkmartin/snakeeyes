From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text.

(* A None key marks a positional-only formal. A present default is
   already an object identity. It is never reevaluated on a call. *)
Definition parameter_slot (Id : Type) := (option text * option Id)%type.

Section Binding.
  Context {Id : Type}.
  Implicit Types (slots : list (parameter_slot Id)) (xs ys spare : list Id)
    (keys : list (text * Id)) (key : option text) (d : option Id) (x : Id).
  Local Notation result := (list Id * list Id)%type.

  Definition keep_default d spare := match d with None => spare | Some y => y :: spare end.
  Definition assign x d (tail : result) := (x :: tail.1, keep_default d tail.2).
  Definition key_match key keys := list_find (λ pair, Some pair.1 = key) keys.

  Fixpoint bind_slots slots xs keys : option result :=
    match slots with
    | [] => match xs, keys with [], [] => Some ([],[]) | _, _ => None end
    | (key,d) :: rest =>
        match xs with
        | x :: tail => assign x d <$> bind_slots rest tail keys
        | [] =>
            match key_match key keys with
            | Some (i,(_,x)) => assign x d <$> bind_slots rest [] (delete i keys)
            | None => match d with
                      | Some x => assign x None <$> bind_slots rest [] keys
                      | None => None
                      end
            end
        end
    end.

  (* The positional prefix wins first. Each following parameter gets
     a matching keyword or its default. Acceptance requires every
     explicit argument to be consumed. The last list records unused
     default references, including ones aliasing an explicit input. *)
  Inductive assigned : list (parameter_slot Id) -> list Id -> list (text * Id) ->
      list Id -> list Id -> Prop :=
    | AllAssigned : assigned [] [] [] [] []
    | Positional key d rest x xs keys ys spare :
        assigned rest xs keys ys spare ->
        assigned ((key,d) :: rest) (x :: xs) keys (x :: ys) (keep_default d spare)
    | ByKeyword k d rest keys i x ys spare :
        keys !! i = Some (k,x) ->
        (∀ j pair, keys !! j = Some pair -> j < i -> pair.1 ≠ k) ->
        assigned rest [] (delete i keys) ys spare ->
        assigned ((Some k,d) :: rest) [] keys (x :: ys) (keep_default d spare)
    | ByDefault key x rest keys ys spare :
        Forall (λ pair, Some pair.1 ≠ key) keys ->
        assigned rest [] keys ys spare ->
        assigned ((key,Some x) :: rest) [] keys (x :: ys) spare.

  Theorem bind_slots_iff slots xs keys ys spare :
    bind_slots slots xs keys = Some (ys,spare) <-> assigned slots xs keys ys spare.
  Proof.
    split.
    - induction slots as [|[key d] rest IH] in xs, keys, ys, spare |- *.
      { destruct xs, keys; try done. intros [= <- <-]. constructor. }
      destruct xs as [|x xs]; cbn [bind_slots].
      + destruct (key_match key keys) as [[i [k x]]|] eqn:Hkey.
        * apply list_find_Some in Hkey as [Hi [<- Hfirst]].
          destruct (bind_slots rest [] (delete i keys)) as [[tail more]|] eqn:Hrest; last done.
          intros [= <- <-]. eapply ByKeyword; [exact Hi| |by apply IH].
          intros j pair Hj Hlt Heq. apply (Hfirst j pair Hj Hlt). by f_equal.
        * destruct d as [x|]; last done.
          destruct (bind_slots rest [] keys) as [[tail more]|] eqn:Hrest; last done.
          intros [= <- <-]. apply ByDefault; [by apply list_find_None in Hkey|by apply IH].
      + destruct (bind_slots rest xs keys) as [[tail more]|] eqn:Hrest; last done.
        intros [= <- <-]. constructor. by apply IH.
    - intros Hbind. induction Hbind; cbn [bind_slots]; first done.
      + by rewrite IHHbind.
      + have Hfind : key_match (Some k) keys = Some (i,(k,x)).
        { apply list_find_Some. split; first done. split; first done.
          intros j pair Hj Hlt [= Heq]. by apply (H0 j pair Hj Hlt). }
        by rewrite Hfind IHHbind.
      + have Hfind : key_match key keys = None by apply list_find_None.
        by rewrite Hfind IHHbind.
  Qed.

  Lemma assigned_length slots xs keys ys spare :
    assigned slots xs keys ys spare -> length ys = length slots.
  Proof. induction 1; cbn; by f_equal. Qed.

  Lemma assigned_prefix slots xs keys ys spare :
    assigned slots xs keys ys spare -> ∃ rest, ys = xs ++ rest.
  Proof.
    intros Hbind. induction Hbind; [by exists []| |by eexists|by eexists].
    destruct IHHbind as [tail ->]. by exists tail.
  Qed.

  Lemma bind_full slots xs :
    length xs = length slots ->
    bind_slots slots xs [] = Some (xs,omap snd slots).
  Proof.
    induction slots as [|[key d] rest IH] in xs |- *;
      destruct xs as [|x xs]; try done.
    intros [= Hlen]. cbn [bind_slots]. rewrite (IH _ Hlen). by destruct d.
  Qed.

  Lemma keep_references xs ys spare d (ds : list Id) :
    xs ++ ds ≡ₚ ys ++ spare ->
    xs ++ keep_default d ds ≡ₚ ys ++ keep_default d spare.
  Proof.
    intros Hperm. destruct d; last done.
    cbn [keep_default]. by rewrite -!Permutation_middle Hperm.
  Qed.

  (* This is an occurrence permutation. It justifies reversible loans
     of arbitrary linear ownership without comparing object identities. *)
  Lemma assigned_permutation slots xs keys ys spare :
    assigned slots xs keys ys spare ->
    xs ++ keys.*2 ++ omap snd slots ≡ₚ ys ++ spare.
  Proof.
    intros Hbind. induction Hbind; first done.
    - apply perm_skip.
      change (xs ++ keys.*2 ++ keep_default d (omap snd rest) ≡ₚ
        ys ++ keep_default d spare).
      rewrite app_assoc. apply keep_references. by rewrite -app_assoc.
    - have Hperm := delete_Permutation keys i (k,x) H.
      rewrite Hperm. apply perm_skip. by apply keep_references.
    - change (keys.*2 ++ x :: omap snd rest ≡ₚ x :: ys ++ spare).
      rewrite -Permutation_middle. by apply perm_skip.
  Qed.
End Binding.
