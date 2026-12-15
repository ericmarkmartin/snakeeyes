From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Collections Mutation
  SetStorage SetFactory SetFamily SetFold TupleSnapshot TupleSet SetMembership.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Binary Stack Reference Status Collections Mutation
  TemporaryKey.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Outcomes.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable source owned receiver : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable tables : table_model W O E.
  Local Notation new frozen := (set_new_spec model runtime source owned frozen).
  Local Notation test := (key_spec runtime receiver tables (ContainsKey SetTable)).
  Local Notation loan := (object_loan receiver owned wp_if_precond).
  Local Notation argument := (live_argument source).

  Lemma wp_checked frozen client make check drop p q src key w out after :
    callable model tables frozen src key w ->
    effect_at (membership model tables release frozen src key) w out after ->
    fntbl_entry client (set_contains_client frozen make check drop) -∗
    new frozen make -∗ test check -∗ decref_spec runtime owned release drop -∗ loan -∗
    argument p src -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v i32 = Some (encode_result bool_code (-1) out).1⌝ ∗
      argument p src ∗ receiver q key ∗ runtime after (pending out) }}.
  Proof.
    iIntros (Hready Hexact) "Hfn Hmake Hcheck Hdrop Hloan Hp Hq Hw".
    iPoseProof (wp_set_new_contains_client model runtime source owned receiver release tables
      frozen client make check drop p q src key w Hready
      with "Hfn Hmake Hcheck Hdrop Hloan Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (reply Hv) "($ & $ & H)". iDestruct "H" as (last Hstep) "Hw".
    apply Hexact in Hstep as [-> ->]. by iFrame.
  Qed.

  (* The finalizer can change the world while the lookup exception
     remains pending. Its effect starts in the post-callback state. *)
  Lemma wp_lookup_failure frozen client make check drop p q src key w x mid e last after :
    effect_at (set_call model frozen src) w (Returned x) mid ->
    table_family tables SetTable mid x ->
    effect_at (find_key tables SetTable x key) mid (Raised e) last ->
    (forall final, release x (Some e) last final <-> final = after) ->
    fntbl_entry client (set_contains_client frozen make check drop) -∗
    new frozen make -∗ test check -∗ decref_spec runtime owned release drop -∗ loan -∗
    argument p src -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      argument p src ∗ receiver q key ∗ runtime after (Some e) }}.
  Proof.
    intros Hmake Htable Hfind Hrelease.
    destruct (lookup_failure model tables release frozen src key w x mid e last after
      Hmake Htable Hfind Hrelease) as [Hready Hexact].
    exact (wp_checked frozen client make check drop p q src key w (Raised e) after Hready Hexact).
  Qed.

  (* Constructor failure bypasses both entry points. It does not
     require any Python operation on the search key. *)
  Lemma wp_skip_lookup frozen client make check drop p q src w e after :
    effect_at (set_call model frozen src) w (Raised e) after ->
    fntbl_entry client (set_contains_client frozen make check drop) -∗
    new frozen make -∗ argument p src -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      argument p src ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hfailed) "Hfn #Hmake Hp Hw".
    have Hbody : set_contains_client frozen make check drop = test_temporary_key make check drop
      by destruct frozen.
    iEval (rewrite Hbody) in "Hfn". iApply (wp_temporary_key with "Hfn").
    iPoseProof ("Hmake" $! p src w with "Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out last Hstep) "H".
    apply Hfailed in Hstep as [-> ->]. iDestruct "H" as "[%Hnull Hw]".
    iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
    iLeft. by iFrame.
  Qed.
End Outcomes.

Section Graph.
  Context `{!refinedcG Σ, Countable Id} {limit : Z}.
  Variable common : hash_value limit.
  Variable classes : set_classes Id.
  Variables target exc tuple_class negative : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable source owned receiver : loc -> Id -> iProp Σ.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation model := (tuple_factory common classes target exc tuple_class base).
  Local Notation tables := (family classes common target negative exc).
  Local Notation result w frozen xs := (built common target classes w frozen xs).
  Local Notation argument := (live_argument source).

  Lemma wp_contains_tuple frozen client make check drop p q src key w xs after :
    source_items tuple_class (Runtime.SetFactory.heap w) src = Some xs ->
    prepared classes target w ->
    (forall final, release target None (result w frozen xs) final <-> final = after) ->
    fntbl_entry client (set_contains_client frozen make check drop) -∗
    set_new_spec model runtime source owned frozen make -∗
    key_spec runtime receiver tables (ContainsKey SetTable) check -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    argument p src -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v,
      ⌜val_to_Z v i32 = Some (bool_code (bool_decide (key ∈ xs)))⌝ ∗
      argument p src ∗ receiver q key ∗ runtime after None }}.
  Proof.
    intros Hsource Hgiven Hrelease.
    destruct (tuple_contains common classes target exc tuple_class negative base release
      w frozen src xs key after Hsource Hgiven Hrelease) as [Hready Hexact].
    exact (wp_checked model runtime source owned receiver release tables frozen
      client make check drop p q src key w (Returned (bool_decide (key ∈ xs))) after Hready Hexact).
  Qed.
End Graph.
