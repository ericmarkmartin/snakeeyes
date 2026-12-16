From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Weakrefs WeakStorage WeakHandoff
  Modules ImportCache CacheBorrow CacheWeakGraph CacheRelease.
From SnakeEyes.Iris Require Import Allocation Ownership WeakStorage WeakHandoff CacheWeakGraph.

(* Start at the return of the reentrant mapping write. Object 0 is
   a class, 1 the newly created module, 2 a weak reference held by
   the observer, 5 the caller's name. No mapping edge keeps object 1 alive. *)
Definition hooks : weak_hooks nat nat :=
  {| weak_class := λ _, 0; none_id := 3;
     supports_weak := λ _ x, x = 1; is_callable := λ _ _, False;
     on_create_error := λ _ _ _ _ _ _, False; on_invalid_weak := λ _ _ _ _ _, False |}.
Definition cls := initial_record 0 (ClassBases []).
Definition data := initial_record 0 Ordinary.
Definition key : nat := 5.
Definition base : weak_world nat :=
  WeakWorld (<[key := Some data]> (<[1 := Some data]> (<[0 := Some cls]> ∅))) ∅.
Definition written := register_weak base 2 0 WeakRef 1 None.
Definition gone := expire written 1.
Definition observers : gmultiset nat := ∅ ⊎ {[+ key +]} ⊎ {[+ 2 +]}.
Definition keepers := observers ⊎ {[+ 1 +]}.
Definition dies (keep : bool) (_ : weak_world nat) (x : nat) :=
  negb keep && Nat.eqb x 1.
Definition after (keep : bool) := if keep then written else gone.
Definition target (keep : bool) := if keep then Some 1 else None.
Definition outcome (keep : bool) := if keep then Returned 1 else Raised 4.

Lemma no_edges : no_incoming (weak_heap written) 1.
Proof.
  intros x d Hne Hd Hedge.
  have Hcase : d = cls ∨ d = weak_record 0 None.
  { rewrite /object_at /written /register_weak /base /=
      !lookup_insert_Some lookup_empty in Hd. naive_solver. }
  destruct Hcase as [-> | ->].
  - destruct Hedge as [[Hcls|Hbase]|[(key & Hfield)|[Hextra|Htuple]]].
    + discriminate.
    + by inversion Hbase.
    + by rewrite /= lookup_empty in Hfield.
    + by inversion Hextra.
    + by inversion Htuple.
  - apply weak_edges in Hedge as [Hcls|Hcb]; discriminate.
Qed.

Lemma unattached : 1 ∉ observers.
Proof. rewrite /observers /key !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  set_solver.
Qed.

Section Example.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat)}.

  Lemma setup :
    ⊢ |==> ∃ γ κ,
      weak_store γ κ written keepers ∗ root γ 1 ∗ object_fact γ 1 1 data ∗
      root γ key ∗ root γ 2 ∗ weak_origin κ 2 WeakRef 1 ∗ object_fact γ 2 1 (weak_record 0 None).
  Proof.
    iMod (new_interpreter_class 0) as (γ) "[Hs Hcls]".
    iDestruct (initial_class_fact with "Hs Hcls") as %Hcls.
    iMod (allocate_initialized _ _ _ 1 0 Ordinary with "Hs") as "[Hs Hmodule]";
      [done|done|done|].
    iDestruct (initial_class_fact with "Hs Hcls") as %Hclass.
    iMod (allocate_initialized _ _ _ key 0 Ordinary with "Hs") as "[Hs Hkey]";
      [done|done|done|].
    iMod (root_acquire _ _ _ key with "Hs") as "[Hs Hname]".
    { by exists data. }
    iMod (new_weak_store with "Hs") as (κ) "Hw".
    iMod (create_weak hooks γ κ base (∅ ⊎ {[+ key +]}) 2 WeakRef 1 None with "Hw")
      as "(Hw & Href & #Horigin & Hrecord & _)".
    { done. }
    { done. }
    { by exists cls, []. }
    { by exists data. }
    { intros cb [=]. }
    { done. }
    iMod (promote_weak_live γ κ written observers 1 with "Hw") as "[Hw Hmodule_root]".
    { by exists data. }
    iModIntro. iExists γ, κ. iFrame. done.
  Qed.

  Local Notation weak := (stored_weak hooks).
  Definition lock_observation keep :=
    transfer hooks written written (after keep) 2 1 (target keep) ∧
    (keep = true -> read_weak weak BorrowTarget 2 written (Returned (Some 1)) written).

  Theorem run keep :
    ⊢ |==> ∃ γ κ,
      weak_store γ κ gone observers ∗ root γ key ∗ root γ 2 ∗ retired γ 1 ∗
      ⌜lock_observation keep ∧
        read_weak weak AcquireTarget 2 gone (Returned None) gone⌝.
  Proof.
    iMod setup as (γ κ) "(Hw & Htemp & Hd & Hkey & Hwatch & #Hlink & Hrecord)".
    iAssert (|==> weak_store γ κ gone observers ∗ retired γ 1 ∗ root γ 2 ∗
        ⌜lock_observation keep⌝)%I with "[Hw Htemp Hd Hwatch Hrecord]" as ">H".
    { destruct keep.
      - iMod (promote_weak_live γ κ written keepers 1 with "Hw") as "[Hw Howner]".
        { by exists data. }
        iMod (kept hooks γ κ written keepers 2 1 0 1 with "Hw Htemp Howner Hlink Hrecord")
          as "(Hw & Howner & Hrecord & %Hlock)"; first done.
        destruct Hlock as [Hlock Hlive].
        (* Promote before the independent owner is released. *)
        iMod (promote_weak_live _ _ _ _ _ Hlive with "Hw") as "[Hw Hclient]".
        iMod (drop_weak_before γ κ written observers 1 1 with "Hw Howner") as "Hw".
        iDestruct (weak_root_live with "Hw Hclient") as %Hclient.
        iDestruct (borrow_target hooks γ κ written keepers 2 WeakRef 1
          with "Hw Hlink Hwatch") as %Hwatch.
        have Htarget : weak_target (weak_heap written) 1 = Some 1 by apply weak_target_exact.
        rewrite Htarget in Hwatch.
        iMod (drop_weak_last γ κ written observers 1 with "Hw Hclient") as "Hw".
        iMod (expire_target γ κ written observers 1 data unattached no_edges with "Hw Hd")
          as "[$ $]".
        iFrame. iPureIntro. by split.
      - iMod (evicted hooks γ κ written observers 2 1 0 1 data with "Hw Htemp Hd Hlink Hrecord")
          as "($ & $ & _ & %Hlock)"; [done|exact unattached|done|exact no_edges|].
        iFrame. iPureIntro. split; first done. by intros [=]. }
    iDestruct "H" as "(Hw & #Hdead & Hwatch & %Hlock)".
    iDestruct (read_retired hooks γ κ gone observers 2 WeakRef 1
      with "Hw Hlink Hwatch Hdead") as %(_ & Hgone & _).
    iModIntro. iExists γ, κ. iFrame "Hw Hkey Hwatch Hdead". done.
  Qed.
End Example.

Section Agreement.
  Context {P : Type}.
  Variable m : cache (weak_world nat) nat P nat.
  Variable keep : bool.
  Hypothesis Hweak : weak_ops m = stored_weak hooks.
  Hypothesis Hrelease : follows (dies keep) m.
  Hypothesis Hmissing : ∀ w e done, unretained m w e done ↔ e = 4 ∧ done = w.

  Lemma observed_case result closed :
    observed m 1 written result closed ->
    result = target keep ∧ weak_target (weak_heap closed) 1 = result.
  Proof.
    have Hstable : stable_decision (dies keep) hooks written 1 by done.
    have Hplain : links written !! 1 = None by done.
    have Hcase := settled_observation (dies keep) hooks m Hweak Hrelease
      written 1 result closed Hplain Hstable.
    by destruct keep.
  Qed.

  (* The generated client may receive any legal weakref, including
     a fresh allocation. Only the result and the target are fixed. *)
  Lemma borrow_result out done :
    borrow_module m 1 written out done ->
    out = outcome keep ∧ weak_target (weak_heap done) 1 = target keep.
  Proof.
    have Htrack := settled_tracks (dies keep) hooks m Hweak Hrelease.
    destruct out as [x|e].
    - intros Hrun. apply (borrow_success _ _ _ _ _ Htrack) in Hrun as [-> (c & Ho & Hd)].
      have [Heq Ht] := observed_case _ _ Ho. apply Hrelease in Hd. subst done.
      apply weak_target_exact in Ht as [_ Hlive].
      destruct keep; last discriminate. split; first done.
      rewrite /settle /dies /=. destruct (links c !! 1); by apply weak_target_exact.
    - intros Hrun. apply (borrow_failure _ _ _ _ _ Htrack) in Hrun
        as [(failed & Hbad & _)|(c & Ho & He)].
      + rewrite Hweak in Hbad. by destruct Hbad.
      + have [Heq Ht] := observed_case _ _ Ho.
        apply Hmissing in He as [-> ->]. by destruct keep.
  Qed.

  (* The ownership derivation witnesses the reuse path in particular. *)
  Lemma borrow_execution :
    lock_observation keep -> borrow_module m 1 written (outcome keep) (after keep).
  Proof.
    intros [Hlock _]. destruct keep.
    - apply (transfer_hit hooks m Hweak written written written 2 1 1 written written Hlock);
        by apply Hrelease.
    - apply (transfer_miss hooks m Hweak written written gone 2 1 gone 4 gone Hlock);
        [by apply Hrelease|by apply Hrelease|by apply Hmissing].
  Qed.
End Agreement.
