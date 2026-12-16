From Stdlib Require Import List String ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult Attributes Methods.
Require SnakeEyes.Runtime.Metadata.

Definition path_name := Metadata.ascii "__fspath__"%string.

(* _PyObject_LookupSpecial selects a class attribute before executing
   its getter. An unbound None or a getter returning None disables the
   method. The descriptor action can install a different future method. *)
Section Lookup.
  Context `{Countable Id} {W Slot E : Type}.
  Variable attrs : attribute_model W Id Slot E.
  Variable disabled : Id -> bool.

  Definition usable d := if disabled d then None else Some d.
  Definition capture d x := map_effect usable (descriptor_value attrs d x).
  Definition lookup_path x : effect W (option Id) E := λ w,
    match find_special attrs path_name w x with
    | Some d => capture d x w
    | None => succeed None w
    end.

  Lemma absent x w :
    find_special attrs path_name w x = None ->
    effect_at (lookup_path x) w (Returned None) w.
  Proof.
    intros Hnone out after. by rewrite /lookup_path Hnone.
  Qed.

  Lemma selected x w d out after :
    find_special attrs path_name w x = Some d ->
    effect_at (descriptor_value attrs d x) w out after ->
    effect_at (lookup_path x) w (map_result usable out) after.
  Proof.
    intros Hd Hbind r last. rewrite /lookup_path Hd.
    by apply (map_at usable _ _ _ _ Hbind).
  Qed.

  Lemma no_getter x w d :
    find_special attrs path_name w x = Some d ->
    getter (descriptor attrs w d) = None ->
    effect_at (lookup_path x) w (Returned (usable d)) w.
  Proof.
    intros Hd Hg. apply (selected x w _ (Returned d) w Hd).
    intros out after. by rewrite /descriptor_value Hg.
  Qed.
End Lookup.
