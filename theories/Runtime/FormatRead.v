From Stdlib Require Import List Arith ZArith ssreflect.
From SnakeEyes.Runtime Require Import Text FormatSyntax FormatFields.
Import ListNotations.
Local Open Scope list_scope.

(* Partition an argument stream by the number consumed per token.
   Both a short stream and trailing arguments are outside this profile. *)
Section Groups.
  Context {T D : Type}.
  Variable arity : T -> nat.
  Fixpoint group (ts : list T) (args : list D) : option (list (T * list D)) :=
    match ts with
    | [] => match args with [] => Some [] | _ => None end
    | t :: rest =>
        let n := arity t in
        let xs := firstn n args in
        if Nat.eqb (length xs) n
        then option_map (cons (t,xs)) (group rest (skipn n args))
        else None
    end.

  Lemma grouped ts args pairs :
    group ts args = Some pairs ->
    map fst pairs = ts /\ flat_map snd pairs = args /\
    Forall (fun p => length (snd p) = arity (fst p)) pairs.
  Proof.
    revert args pairs. induction ts as [|t ts IH]; intros args pairs H.
    - destruct args; inversion H. repeat split. constructor.
    - simpl in H.
      destruct (Nat.eqb (length (firstn (arity t) args)) (arity t)) eqn:E; last discriminate.
      destruct (group ts (skipn (arity t) args)) as [more|] eqn:G; last discriminate.
      inversion H; subst pairs. apply Nat.eqb_eq in E.
      destruct (IH _ _ G) as [Hts [Hargs Hl]]. simpl.
      rewrite Hts Hargs firstn_skipn. repeat split. by constructor.
  Qed.

  Context {A : Type}.
  Variable tag : A -> T.
  Variable values : A -> list D.
  Variable count : forall a, length (values a) = arity (tag a).

  Lemma group_plan ps :
    group (map tag ps) (flat_map values ps) =
      Some (map (fun a => (tag a,values a)) ps).
  Proof.
    induction ps as [|p ps IH]; first done.
    simpl. rewrite -(count p) firstn_app skipn_app Nat.sub_diag firstn_all skipn_all.
    simpl. by rewrite app_nil_r Nat.eqb_refl IH.
  Qed.
End Groups.

Definition stars (b : amount) := match b with Star => 1 | _ => 0 end.
Definition arity t :=
  match t with
  | Conversion _ w p op =>
      stars w + (stars p + match op with Alternative _ => 2 | _ => 1 end)
  | _ => 0
  end.

Definition decode {D} s (args : list D) :=
  match parse s with None => None | Some ts => group arity ts args end.

Lemma decode_plan {O S P D} (values : piece O S P -> list D)
    (count : forall a, length (values a) = arity (shape a)) s ps :
  parse s = Some (map shape ps) ->
  decode s (flat_map values ps) = Some (map (fun a => (shape a,values a)) ps).
Proof. intros H. unfold decode. rewrite H. by apply group_plan. Qed.

Example short_dynamic : decode [37%Z;42%Z;86%Z] [1;2] = None.
Proof. reflexivity. Qed.
