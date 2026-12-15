From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number SequenceStorage DictStorage SetRemoval
  SetStorage LinearSet LinearAdd LinearRemoval SetSingleton.
From SnakeEyes.Iris Require Import Ownership SetState SetRun.

Section Cycle.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id),
            !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ ζ δ : gname.
  Variable target exc : Id.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Implicit Types (w : state) (x key : Id).
  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Variable negative : Id.
  Local Notation good := (valid common target).
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).

  Local Notation add := (perform_add γ η κ ζ δ target exc common negative).
  Local Notation contains := (perform_contains γ η κ ζ δ target exc common negative).
  Local Notation discard := (perform_discard γ η κ ζ δ target exc common negative).
  Local Notation reset := (perform_clear γ η κ ζ δ target exc common negative).
  Local Notation pop := (perform_take γ η κ ζ δ target exc common negative).
  Local Notation miss := (perform_empty γ η κ ζ δ target exc common negative).

  (* The second insertion needs a collision check. Clearing both keys
     must leave the original caller roots intact. *)
  Lemma collide_then_clear w x key other :
    good w x -> members (table w x) = [] -> key ≠ other ->
    hold x -∗ hold key -∗ hold other -∗ runtime w None ==∗
    ∃ after, hold x ∗ hold key ∗ hold other ∗ runtime after None ∗
      ⌜good after x /\ members (table after x) = [] /\
        [other; key] ≡ₚ members (table (inserted common (inserted common w x key) x other) x)⌝.
  Proof.
    iIntros (Hgood Hempty Hne) "Hx Hk Hother Hw".
    iMod (add w x key Hgood with "Hx Hk Hw") as "(Hx & Hk & Hw)".
    set first := inserted common w x key.
    have [Hfirst Hone] := singleton_add _ _ _ _ key Hgood Hempty.
    iMod (add first x other Hfirst with "Hx Hother Hw") as "(Hx & Hother & Hw)".
    set second := inserted common first x other.
    have [Hsecond Hperm] := inserted_members _ _ _ _ other Hfirst.
    have Hfresh : other ∉ members (table first x).
    { rewrite /first Hone elem_of_cons elem_of_nil.
      intros [He|Hfalse]; [apply Hne; symmetry; exact He|exact Hfalse]. }
    rewrite /first in Hfresh. rewrite (bool_decide_false _ Hfresh) Hone in Hperm.
    iMod (reset second x Hsecond with "Hx Hw") as "(Hx & Hw)".
    have [Hvalid [Hcleared _]] := clear_valid _ _ _ _ Hsecond.
    iModIntro. iExists (cleared second x). iFrame. iPureIntro.
    split; first exact Hvalid. split; [exact Hcleared|exact Hperm].
  Qed.

  (* Insertion of an existing key does not create a second edge.
     Discard is idempotent, including the reported miss. *)
  Lemma duplicate_then_discard w x key :
    good w x -> members (table w x) = [] ->
    hold x -∗ hold key -∗ runtime w None ==∗
    ∃ after (test removed missing : api_result bool Id), hold x ∗ hold key ∗ runtime after None ∗
      ⌜good after x /\ members (table after x) = [] /\ test = Returned true /\
        removed = Returned true /\ missing = Returned false⌝.
  Proof.
    iIntros (Hgood Hempty) "Hx Hk Hw".
    iMod (add w x key Hgood with "Hx Hk Hw") as "(Hx & Hk & Hw)".
    set first := inserted common w x key.
    have [Hfirst Hone] := singleton_add _ _ _ _ key Hgood Hempty.
    iMod (add first x key Hfirst with "Hx Hk Hw") as "(Hx & Hk & Hw)".
    iEval (rewrite (singleton_duplicate _ _ _ _ _ Hfirst Hone)) in "Hw".
    have Hin : key ∈ members (table first x) by rewrite /first Hone; left.
    iMod (contains first x key Hfirst with "Hx Hk Hw") as (test Htest) "(Hx & Hk & Hw)".
    subst test.
    iMod (discard first x key Hfirst with "Hx Hk Hw") as (removed Hremoved) "(Hx & Hk & Hw)".
    subst removed.
    have [Hvalid Hgone] := singleton_discard _ _ _ _ _ Hfirst Hone.
    set absent := discarded first x key.
    iMod (discard absent x key Hvalid with "Hx Hk Hw") as (missing Hmissing) "(Hx & Hk & Hw)".
    have Hmiss : key ∉ members (table absent x).
    { rewrite /absent /first Hgone. intros Hbad. inversion Hbad. }
    have Hsame : discarded absent x key = absent.
    { by rewrite /discarded (absent_location _ _ _ _ _ Hvalid Hmiss). }
    subst missing. iEval (rewrite Hsame) in "Hw".
    iModIntro. iExists absent,(Returned (bool_decide (key ∈ members (table first x)))),
      (Returned (bool_decide (key ∈ members (table first x)))),
      (Returned (bool_decide (key ∈ members (table absent x)))). iFrame. iPureIntro.
    split; first exact Hvalid. split; first exact Hgone.
    by rewrite (bool_decide_true _ Hin) (bool_decide_false _ Hmiss).
  Qed.

  (* The selected edge becomes another independent caller reference.
     It survives the empty-pop exception, as does the original key. *)
  Lemma pop_twice w x key :
    good w x -> members (table w x) = [] ->
    hold x -∗ hold key -∗ runtime w None ==∗
    ∃ after, hold x ∗ hold key ∗ hold key ∗ runtime after (Some exc) ∗
      ⌜good after x /\ members (table after x) = []⌝.
  Proof.
    iIntros (Hgood Hempty) "Hx Hk Hw".
    iMod (add w x key Hgood with "Hx Hk Hw") as "(Hx & Hk & Hw)".
    set first := inserted common w x key.
    have [Hfirst Hone] := singleton_add _ _ _ _ key Hgood Hempty.
    destruct (singleton_pop _ _ _ _ _ Hfirst Hone) as (i & Hnext & Hlast & Hgone).
    iMod (pop first x i key Hfirst Hnext with "Hx Hw") as "(Hx & Hnew & Hw)".
    set last := removed first x i (i + 1).
    iMod (miss last x Hlast Hgone with "Hx Hw") as "(Hx & Hw)".
    iModIntro. iExists last. iFrame. done.
  Qed.
End Cycle.
