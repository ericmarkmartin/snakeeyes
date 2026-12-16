From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dictionary Lookup Names
  Modules ImportCache OptionalScope.

Section Access.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Local Notation ops := (module_ops m).
  Local Notation ns := (names ops).
  Local Notation release := (release_value ops).

  (* The table is captured before the lookup. In particular, if the
     lookup changed the mapping, the cleanup still uses the old one. *)
  Definition probe_at w d name : effect W (option O) E :=
    if exact_dict m w d then lookup_value (dictionaries ns) d name
    else optional_lookup (lookups ns) Item d name.

  Lemma find_at name w out done next :
    effect_at (probe_at w (table m w) name) w out done ->
    (forall after, release (table m w) (pending out) done after <-> after = next) ->
    effect_at (find m name) w out next.
  Proof.
    intros Hread Hdrop r after. unfold find.
    have Hprobe : effect_at (probe m (table m w) name) w out done.
    { intros b u. unfold probe,probe_at in *. by destruct (exact_dict m w (table m w)). }
    by apply (cleanup_at _ _ _ _ _ _ _ Hprobe Hdrop).
  Qed.

  Definition spec_lookup obj : effect W (option O) E :=
    optional_lookup (lookups ns) Attribute obj (key_for ops ModuleSpec).

  Definition flag_lookup spec : effect W (option O) E :=
    optional_lookup (lookups ns) Attribute spec (initializing_key m).

  Definition flag_value spec :=
    optional_scope release (flag_lookup spec) (truth m) false.

  Lemma scoped_initializing obj :
    initializing m obj = optional_scope release (spec_lookup obj) flag_value false.
  Proof. reflexivity. Qed.

  (* A failing truth test must survive both releases. The inner value
     and outer specification may be aliases. *)
  Lemma truth_at obj spec value w read_spec read_flag out done inner outer :
    effect_at (spec_lookup obj) w (Returned (Some spec)) read_spec ->
    effect_at (flag_lookup spec) read_spec (Returned (Some value)) read_flag ->
    effect_at (truth m value) read_flag out done ->
    (forall after, release value (pending out) done after <-> after = inner) ->
    (forall after, release spec (pending out) inner after <-> after = outer) ->
    effect_at (initializing m obj) w out outer.
  Proof.
    intros Hspec Hflag Htruth Hvalue Houter.
    rewrite scoped_initializing. eapply scope_present_at; [exact Hspec| |exact Houter].
    eapply scope_present_at; eassumption.
  Qed.

  Lemma skip_at name obj w after :
    effect_at (initializing m obj) w (Returned false) after ->
    effect_at (ensure_initialized m name obj) w (Returned tt) after.
  Proof. intros H. apply (chain_success_at _ _ _ _ _ _ _ H). by intros out final. Qed.

  Lemma abort_at name obj w e after :
    effect_at (initializing m obj) w (Raised e) after ->
    effect_at (ensure_initialized m name obj) w (Raised e) after.
  Proof. apply chain_error_at. Qed.

  Lemma waiter_failed_at name obj w ready e after :
    effect_at (initializing m obj) w (Returned true) ready ->
    effect_at (wait m name) ready (Raised e) after ->
    effect_at (ensure_initialized m name obj) w (Raised e) after.
  Proof.
    intros Hinit Hwait. apply (chain_success_at _ _ _ _ _ _ _ Hinit).
    by apply chain_error_at.
  Qed.

  Lemma waited_at name obj w ready waiter done next :
    effect_at (initializing m obj) w (Returned true) ready ->
    effect_at (wait m name) ready (Returned waiter) done ->
    (forall after, release waiter None done after <-> after = next) ->
    effect_at (ensure_initialized m name obj) w (Returned tt) next.
  Proof.
    intros Hinit Hwait Hdrop. apply (chain_success_at _ _ _ _ _ _ _ Hinit).
    apply (chain_success_at _ _ _ _ _ _ _ Hwait).
    eapply cleanup_at; [|exact Hdrop]. by intros out final.
  Qed.
End Access.
