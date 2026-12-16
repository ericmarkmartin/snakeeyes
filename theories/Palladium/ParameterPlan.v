From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text VectorArguments Evaluation.
From SnakeEyes.Palladium Require Import ParameterSlots.
Local Open Scope nat_scope.

(* A fixed signature with a positional-only prefix, a remaining
   positional-or-keyword suffix, and no *args or **kwargs. *)
Record parameter_layout := Parameters {
  parameter_names : list text;
  positional_only : nat
}.

Section Plan.
  Context {Id : Type}.
  Implicit Types (l : parameter_layout) (ds : list Id)
    (p : parameters Id) (spellings : list text).
  Local Notation arity l := (length (parameter_names l)).
  Local Notation pairs p := (vector_keywords (arguments p)).

  Definition slot_keys l :=
    replicate (positional_only l) None ++
      (Some <$> drop (positional_only l) (parameter_names l)).
  Definition slot_defaults l ds :=
    replicate (arity l - length ds) None ++ (Some <$> ds).
  Definition parameter_rows l ds : list (parameter_slot Id) :=
    zip (slot_keys l) (slot_defaults l ds).
  Definition named_values p spellings := zip spellings (pairs p).*2.

  Definition layout_valid l p spellings :=
    NoDup (parameter_names l) ∧ positional_only l ≤ arity l ∧
    length (defaults p) ≤ arity l ∧ length spellings = length (pairs p).
  #[local] Instance layout_dec l p spellings : Decision (layout_valid l p spellings).
  Proof. unfold layout_valid. apply _. Defined.

  Definition parameter_values p := vector_values (arguments p) ++ defaults p.

  (* Look at spellings, never at string pointer equality. The text
     evidence for the incoming argument keys is checked separately. *)
  Definition argument_plan l p spellings :=
    if bool_decide (layout_valid l p spellings ∧ NoDup spellings)
    then bind_slots (parameter_rows l (defaults p))
      (vector_positional (arguments p)) (named_values p spellings)
    else None.

  Lemma argument_plan_iff l p spellings ys spare :
    argument_plan l p spellings = Some (ys,spare) <->
    layout_valid l p spellings ∧ NoDup spellings ∧
      assigned (parameter_rows l (defaults p)) (vector_positional (arguments p))
        (named_values p spellings) ys spare.
  Proof.
    rewrite /argument_plan.
    case_bool_decide; [rewrite bind_slots_iff|]; naive_solver.
  Qed.

  Lemma parameter_columns l ds :
    positional_only l ≤ arity l -> length ds ≤ arity l ->
    (parameter_rows l ds).*1 = slot_keys l ∧
    (parameter_rows l ds).*2 = slot_defaults l ds ∧
    length (parameter_rows l ds) = arity l.
  Proof.
    intros Hkeys Hds.
    have Hleft : length (slot_keys l) = arity l.
    { by rewrite /slot_keys length_app length_replicate length_fmap length_drop; lia. }
    have Hright : length (slot_defaults l ds) = arity l.
    { by rewrite /slot_defaults length_app length_replicate length_fmap; lia. }
    unfold parameter_rows. split; first by apply fst_zip; lia.
    split; first by apply snd_zip; lia. by rewrite length_zip Hleft Hright Nat.min_id.
  Qed.

  Lemma parameter_default_ids l ds :
    positional_only l ≤ arity l -> length ds ≤ arity l ->
    omap snd (parameter_rows l ds) = ds.
  Proof.
    intros Hkeys Hds. destruct (parameter_columns l ds Hkeys Hds) as [_ [Hcol _]].
    have Heq : ∀ rows : list (parameter_slot Id), omap snd rows = omap id rows.*2.
    { induction rows as [|[key [d|]] rows IH]; cbn; congruence. }
    rewrite Heq Hcol /slot_defaults omap_app.
    have Hnone : ∀ n, omap id (replicate n (@None Id)) = [].
    { induction n; done. }
    rewrite Hnone app_nil_l. clear Hds Hcol. induction ds; cbn; congruence.
  Qed.

  Theorem argument_plan_exact l p spellings ys spare :
    argument_plan l p spellings = Some (ys,spare) ->
    length ys = arity l ∧ parameter_values p ≡ₚ ys ++ spare.
  Proof.
    intros [[_ [Hkeys [Hds Hpairs]]] [_ Hbind]]%argument_plan_iff.
    split.
    - rewrite (assigned_length _ _ _ _ _ Hbind). by apply parameter_columns.
    - apply assigned_permutation in Hbind.
      have Hkv : (named_values p spellings).*2 = (pairs p).*2.
      { apply snd_zip. by rewrite length_fmap Hpairs. }
      rewrite (parameter_default_ids _ _ Hkeys Hds) Hkv in Hbind.
      by rewrite /parameter_values /vector_values -app_assoc.
  Qed.

  Lemma argument_plan_prefix l p spellings ys spare :
    argument_plan l p spellings = Some (ys,spare) ->
    ∃ suffix, ys = vector_positional (arguments p) ++ suffix.
  Proof. intros [_ [_ Hbind]]%argument_plan_iff. by eapply assigned_prefix. Qed.

  Lemma argument_plan_full l p :
    layout_valid l p [] -> length (vector_positional (arguments p)) = arity l ->
    argument_plan l p [] = Some (vector_positional (arguments p),defaults p).
  Proof.
    intros Hvalid Hlen. rewrite /argument_plan. case_bool_decide as Hok; last by exfalso; apply Hok; split; [done|constructor].
    destruct Hvalid as [_ [Hkeys [Hds _]]].
    destruct (parameter_columns _ _ Hkeys Hds) as [_ [_ Hrows]].
    have Heq : length (vector_positional (arguments p)) = length (parameter_rows l (defaults p))
      by lia.
    by rewrite /named_values /= (bind_full _ _ Heq) (parameter_default_ids _ _ Hkeys Hds).
  Qed.
End Plan.

Section Keys.
  Context {W Id E : Type}.
  Variable tm : text_model W Id E.

  (* Exact strings can be compared by payload in this profile. A
     string subclass with a user-defined equality needs another path. *)
  Definition checked_keywords w (p : parameters Id) (spellings : list text) :=
    Forall2 (λ x key, exact_string tm w x = true ∧ string_view tm w x key)
      (vector_keys (arguments p)) spellings.

  Lemma checked_keyword_length w p spellings :
    checked_keywords w p spellings ->
    length spellings = length (vector_keywords (arguments p)).
  Proof.
    intros H. apply Forall2_length in H. by rewrite /vector_keys length_fmap in H.
  Qed.

  Lemma checked_keyword_payload w p spellings i x value key :
    checked_keywords w p spellings ->
    vector_keywords (arguments p) !! i = Some (x,value) -> spellings !! i = Some key ->
    valid_text key ∧ payload tm w x = Some key ∧
    named_values p spellings !! i = Some (key,value).
  Proof.
    intros H Hpair Hkey. destruct (keyword_position _ _ _ _ Hpair) as [Hx _].
    destruct (Forall2_lookup_lr _ _ _ _ _ _ H Hx Hkey) as [_ [Htext Hpayload]].
    split; first done. split; first done. apply lookup_zip_Some. split; first done.
    by rewrite list_lookup_fmap Hpair.
  Qed.

  Lemma checked_keywords_unique w p left right :
    checked_keywords w p left -> checked_keywords w p right -> left = right.
  Proof.
    unfold checked_keywords. intros Hl Hr. induction Hl as [|x a xs left Hx Hl IH] in right, Hr |- *.
    - by inversion Hr.
    - inversion Hr; subst. f_equal; last by apply IH.
      unfold string_view in *. naive_solver.
  Qed.
End Keys.
